# Test of the moves of edges (Section 5.2) in PG(m-1,2) and AG(d,3): the list is built once, then many random defect tables are treated.
# Tables: random clean signed sums of moved lines and label-zero exchanges. Phi, Psi and the cap on the points are not tested. Seeds fixed.
import numpy as np, random, sys, time
random.seed(5); np.random.seed(5); t0=time.time()
def geometry(kind,d):
    if kind==2: vec=[tuple((x>>i)&1 for i in range(d)) for x in range(1,2**d)]; q=2
    else: vec=[tuple((x//3**i)%3 for i in range(d)) for x in range(3**d)]; q=3
    num={v:i for i,v in enumerate(vec)}; N=len(vec); third=lambda x,y: num[tuple((-a-b)%q for a,b in zip(vec[x],vec[y]))]
    return N,np.array(vec),q,third
def arcs_graph(m):                       # the levelled graph of the lemma
    s=0
    while 2**s<m: s+=1
    A=[]
    for i in range(m): A+= [(('J',i),(0,i)),((0,i),('J',i))]
    for l in range(s):
        z=2**(s-l)
        for v in range(2**s):
            A+=[((l,v),(l+1,v)),((l+1,v),(l,v))]
            if v%z<z//2: A+=[((l,v),(l,v+z//2)),((l,v+z//2),(l,v))]
    return s,A
def choose(m,s,f):
    out=[]; F=list(f)+[0]*(2**s-m)
    def put(a,b,x):
        if x: out.append((a,b) if x==1 else (b,a))
    for i in range(m): put(('J',i),(0,i),f[i])
    for l in range(s):
        z=2**(s-l); g=[0]*2**s
        for b in range(0,2**s,z):
            odd=[v for v in range(b,b+z//2) if (F[v]+F[v+z//2])%2]; random.shuffle(odd); up=set(odd[:len(odd)//2])
            for v in range(b,b+z//2):
                c=F[v]+F[v+z//2]; g[v]=(c+1)//2 if v in up else c//2; g[v+z//2]=c-g[v]; put((l,v),(l,v+z//2),F[v]-g[v])
        for v in range(2**s): put((l,v),(l+1,v),g[v])
        F=g
    assert not any(F); return out
def run(kind,d,b,tables):
    N,vec,q,third=geometry(kind,d); D=(N-1)//2
    # defects come from: class i (a set of lines) covers some points twice (+) and misses others (-).
    m=D*b; s,A=arcs_graph(m); idx={}
    formal=[(l,v) for l in range(s+1) for v in range(2**s)]; random.shuffle(formal)
    for c,x in enumerate(formal): idx[x]=c%D
    for i in range(m): idx[('J',i)]=i//b
    # defect tables first need Gamma: make 'tables' random tables and let Gamma be the union of their supports if the signs agree
    G=np.zeros((D,N),dtype=np.int8); T=[]
    for _ in range(tables):
        X=np.zeros((D,N),dtype=np.int8); size=[0]*D
        for _ in range(D//2):            # a random signed combination of moved lines and of exchanges, clean and compatible with G
            i,j=random.sample(range(D),2)
            if random.random()<.6 and size[i]<b and size[j]>-b:
                x,y=random.sample(range(N),2); pts=[(x,1),(y,1),(third(x,y),1)]
            else:                        # x1+x2=y1+y2 (balanced, label zero)
                x1,x2,y1=random.sample(range(N),3); w=tuple((vec[x1]+vec[x2]-vec[y1])%q)
                if kind==2 and not any(w): continue
                y2=int(np.where((vec==np.array(w)).all(1))[0][0]); pts=[(x1,1),(x2,1),(y1,-1),(y2,-1)]
                if len({p for p,_ in pts})<4: continue
            if len({p for p,_ in pts})==len(pts) and all(X[i,p]==0 and X[j,p]==0 and G[i,p]!=-e and G[j,p]!=e for p,e in pts):
                for p,e in pts: X[i,p]=e; X[j,p]=-e; G[i,p]=e; G[j,p]=-e
                if len(pts)==3: size[i]+=1; size[j]-=1
        r=X.sum(1); assert (r%3==0).all()
        if abs(r).max()<=3*b: T.append(X)
    # the list of displacements
    used=G!=0; load=np.zeros(N,int); lines=set(); L={}; cap=None; fails=0
    for (u,v) in A:
        i,j=idx[u],idx[v]
        if i==j: continue
        ok=~(used[i]|used[j]); P=np.flatnonzero(ok); P=P[np.argsort(load[P]+np.random.rand(len(P)))]
        for t in range(400):
            x,y=random.sample(list(P[:max(20,len(P)//2)]),2) if len(P)>=20 else (None,None)
            if x is None: break
            z=third(int(x),int(y)); e=frozenset((int(x),int(y),z))
            if len(e)==3 and ok[z] and e not in lines: break
        else: x=None
        if x is None: fails+=1; continue
        lines.add(e); L[(u,v)]=(i,j,tuple(e))
        for p in e: used[i,p]=used[j,p]=True; load[p]+=1
    if fails: print(kind,d,'b',b,'list not completed:',fails,'arcs without a line (parameters too small)'); return
    S1=np.zeros((D,N),dtype=np.int8)
    for i,j,e in L.values():
        for p in e: assert S1[i,p]==0 and S1[j,p]==0 and G[i,p]==0 and G[j,p]==0; S1[i,p]=1; S1[j,p]=-1
    sizes=[]
    for X in T:
        dl=X.sum(1)//3; f=[]
        for i in range(D): f+= [int(np.sign(dl[i]))]*abs(int(dl[i]))+[0]*(b-abs(int(dl[i])))
        ch=[a for a in choose(m,s,f) if idx[a[0]]!=idx[a[1]]]; Y=X.astype(int).copy()
        for a in ch:
            i,j,e=L[a]
            for p in e: Y[i,p]-=1; Y[j,p]+=1
        assert abs(Y).max()<=1 and (Y.sum(1)==0).all() and (Y.sum(0)==0).all() and not ((Y@vec)%q).any()
        assert ((Y!=0)<=((G!=0)|(S1!=0))).all() and (Y[G!=0]==X[G!=0]).all() and (Y[S1!=0]*S1[S1!=0]<=0).all()
        sizes.append((int((dl!=0).sum()),int(abs(dl).max()),len(ch)))
    print(f'{"PG" if kind==2 else "AG"} d={d} N={N} D={D} b={b}: list {len(L)} displacements, places per row <= {int((S1!=0).sum(1).max())}, per column <= {int((S1!=0).sum(0).max())}; {len(T)} tables corrected; (wrong classes, max|delta|, displacements used) e.g. {sizes[:3]}; {time.time()-t0:.0f}s',flush=True)
run(2,8,1,6); run(2,9,1,6); run(3,6,1,6); run(2,10,2,6)
