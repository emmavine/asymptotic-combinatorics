# Test of the paths of Section 10 on tables of Z_M x D_8, with the two orders of the imposed colours.
# "new": h h' F a d mu F lambda h' h (the paper);  "old": h h' F a F d mu lambda h' h.
import random, itertools
random.seed(2)
def direct(t1,t2):
    a,b=len(t1),len(t2)
    return [[t1[x//b][y//b]*b+t2[x%b][y%b] for y in range(a*b)] for x in range(a*b)]
def cyc(n): return [[(i+j)%n for j in range(n)] for i in range(n)]
def dihedral(m):
    # order 2m: (r,s)
    f=lambda a,b:((a[0]+(b[0] if a[1]==0 else -b[0]))%m,(a[1]+b[1])%2)
    E=[(r,s) for s in range(2) for r in range(m)]; ix={e:i for i,e in enumerate(E)}
    return [[ix[f(a,b)] for b in E] for a in E]
def abelianization(t):
    n=len(t); e=[i for i in range(n) if t[i][i]==i][0]
    inv=[t[i].index(e) for i in range(n)]
    D={t[t[a][b]][t[inv[a]][inv[b]]] for a in range(n) for b in range(n)}
    while True:
        N=D|{t[a][b] for a in D for b in D}
        if N==D: break
        D=N
    lab={}; 
    cos=[]
    for g in range(n):
        c=frozenset(t[g][d] for d in D)
        if c not in cos: cos.append(c)
        lab[g]=cos.index(c)
    m=len(cos); rep=[min(c) for c in cos]
    ht=[[lab[t[rep[i]][rep[j]]] for j in range(m)] for i in range(m)]
    return lab,ht,len(D)
def setup(t):
    n=len(t); L=t
    colinv=[[0]*n for _ in range(n)]; rowinv=[[0]*n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            rowinv[x][L[x][y]]=y      # P_c(x)=rowinv[x][c]
            colinv[y][L[x][y]]=x      # P_c^{-1}(y)=colinv[y][c]
    lab,ht,b=abelianization(t); h=len(ht)
    e=[i for i in range(h) if ht[i][i]==i][0]; neg=[ht[i].index(e) for i in range(h)]
    fib=[[g for g in range(n) if lab[g]==c] for c in range(h)]
    return dict(n=n,L=L,row=rowinv,col=colinv,lab=lab,add=ht,neg=neg,zero=e,fib=fib,b=b,h=h)
def sub(S,x,y): return S['add'][x][S['neg'][y]]
def minimal(S,z):
    idx=list(range(len(z))); out=[]
    while idx:
        done=False
        for r in range(1,len(idx)+1):
            for c in itertools.combinations(idx,r):
                s=S['zero']
                for i in c: s=S['add'][s][z[i]]
                if s==S['zero']: out.append(c); idx=[i for i in idx if i not in c]; done=True; break
            if done: break
        assert done
    return out
def data(S,k,side):
    # names x_s,y_s,u_s,v_s and colours a_s,d_s, on side A (0) or B (1) for x,y
    n=S['n']; step=S['row'] if side==0 else S['col']
    while True:
        xs=random.sample(range(n),2*k); us=[]; cs=[]
        for w in xs:
            c=random.randrange(n); cs.append(c); us.append(step[w][c])
        if len(set(cs))<2*k or len(set(us))<2*k: continue
        x=xs[:k]; y=xs[k:]; z=[sub(S,S['lab'][x[s]],S['lab'][y[s]]) for s in range(k)]
        t=S['zero']
        for q in z: t=S['add'][t][q]
        if t==S['zero']: return x,y,us[:k],us[k:],cs[:k],cs[k:],z
def trial2(S,D,m,old):
    # u,v on side A; x,y on side B.  old=True: word h1h2 F a F d mu lam h2h1 ; old=False: h1h2 F a d mu F lam h2h1
    n=S['n']; x,y,u,v,a,d,z=D; k=len(x); lam=[None]*k; mu=[None]*k
    for c in minimal(S,z):
        l=random.randrange(S['h']); labs=[]
        for s in c: labs.append(l); l=sub(S,l,z[s])
        for q,s in enumerate(c): lam[s]=random.choice(S['fib'][labs[q]])
        for q,s in enumerate(c): mu[s]=lam[c[(q+1)%len(c)]]
    st=[S['row'],S['col']]; V0=list(u)+list(v);V1=list(x)+list(y); odd=[];even=[]
    for s in range(k):
        t=0
        while True:
            t+=1
            if t>4000: return None
            h1,h2=random.randrange(n),random.randrange(n); f=[random.randrange(n) for _ in range(m)]
            word=[h1,h2]+f+([a[s]]+f+[d[s],mu[s],lam[s]] if old else [a[s],d[s],mu[s]]+f+[lam[s]])+[h2,h1]
            pos=[u[s]]
            for q,c in enumerate(word): pos.append(st[q%2][pos[-1]][c])
            if pos[-1]==v[s]: break
        odd+=word[0::2]; even+=word[1::2]; V0+=pos[2:-1:2]; V1+=pos[1::2]
    assert sorted(a+even)==sorted(d+odd)
    return len(set(V0))==len(V0) and len(set(V1))==len(V1) and len(set(a+even))==len(a+even)
for M in (45,225,451):
    t=direct(cyc(M),dihedral(4)); S=setup(t); n=S['n']
    g=lambda i,w: (i%M)*8+(2 if w else 0)   # t^i w^.. ; dihedral element (r,s) has index 4 s + r ; w=(2,0)
    e=[i for i in range(8) if dihedral(4)[i][i]==i]; assert e==[0]
    u=[g(0,0),g(3,0)]; v=[g(1,0),g(2,1)]; a=[g(0,0),g(6,0)]; d=[g(0,1),g(6,1)]
    x=[S['row'][u[s]][a[s]] for s in range(2)]; y=[S['row'][v[s]][d[s]] for s in range(2)]
    z=[sub(S,S['lab'][x[s]],S['lab'][y[s]]) for s in range(2)]
    D=(x,y,u,v,a,d,z)
    for m in (2,4):
        for old in (True,False):
            r=[trial2(S,D,m,old) for _ in range(500)]
            print(f"C_{M} x D8, n={n}, m={m}, {'old word' if old else 'new word'}: valid {sum(q is True for q in r)/500:.3f}")
