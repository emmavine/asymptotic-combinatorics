# Exact checks for the parity step.
# (A) sign relation: prod sgn(rows) * prod sgn(columns) = prod sgn(phi_u) prod sgn(psi_v), for two factorizations of one k-regular graph.
# (B) two free cells: E[sgn(g_b) 1(single cycle)] = 0 as soon as x >= 2 outputs of the first cell lead to the second one (all cases, small sizes).
# (C) E|det Z|^{2m} / E|per Z|^{2m}: signed against unsigned weight of the profiles (k = 2, 3 exact; larger k by the closed form and the bound).
import itertools, random, math
from fractions import Fraction as F
def sgn(p):
    s=1; seen=[0]*len(p)
    for i in range(len(p)):
        if not seen[i]:
            c=0
            while not seen[i]: seen[i]=1; i=p[i]; c+=1
            s*=(-1)**(c-1)
    return s
random.seed(3); bad=0; cnt=0; signs={1:0,-1:0}
def randfact(m,k):   # random k-regular graph as union of k disjoint permutations
    while True:
        P=[random.sample(range(m),m) for _ in range(k)]
        if all(len({p[u] for p in P})==k for u in range(m)): return P
def refact(P,m,k):   # another factorization by random Kempe exchanges
    P=[p[:] for p in P]
    for _ in range(200):
        a,b=random.sample(range(k),2); inv=[0]*m
        for u in range(m): inv[P[b][u]]=u
        u=random.randrange(m); c=[]; x=u
        while True:
            c.append(x); x=inv[P[a][x]]
            if x==u: break
        for x in c: P[a][x],P[b][x]=P[b][x],P[a][x]
    return P
for _ in range(400):
    m,k=random.choice([(7,3),(8,3),(9,4),(10,4)]); 
    P=randfact(m,k); Q=refact(P,m,k); s=1
    for p in P+Q: s*=sgn(p)
    t=1
    for u in range(m): t*=sgn([ [q[u] for q in Q].index(P[a][u]) for a in range(k)])
    Pi=[[0]*m for _ in range(k)]; Qi=[[0]*m for _ in range(k)]
    for a in range(k):
        for u in range(m): Pi[a][P[a][u]]=u; Qi[a][Q[a][u]]=u
    for v in range(m): t*=sgn([ [q[v] for q in Qi].index(Pi[a][v]) for a in range(k)])
    bad+= s!=t; cnt+=1; signs[t]+=1
# pairs of factorizations with sign -1: disjoint copies of K_{3,3}, cyclic or anticyclic factorization of each copy, relabelled
for _ in range(200):
    b=random.randint(2,3); m=3*b; k=3
    P=[[0]*m for _ in range(3)]; Q=[[0]*m for _ in range(3)]
    for j in range(b):
        t=random.randint(0,1); w=random.randint(0,1)
        for x in range(3):
            for a in range(3):
                P[a][3*j+x]=3*j+((x+a) if t else (a-x))%3; Q[a][3*j+x]=3*j+((x+a) if w else (a-x))%3
    random.shuffle(Q); lab=random.sample(range(m),m); inv=random.sample(range(m),m)
    P=[[lab[p[inv[u]]] for u in range(m)] for p in P]; Q=[[lab[p[inv[u]]] for u in range(m)] for p in Q]
    s=1
    for p in P+Q: s*=sgn(p)
    t=1
    for u in range(m): t*=sgn([ [q[u] for q in Q].index(P[a][u]) for a in range(k)])
    Pi=[[0]*m for _ in range(k)]; Qi=[[0]*m for _ in range(k)]
    for a in range(k):
        for u in range(m): Pi[a][P[a][u]]=u; Qi[a][Q[a][u]]=u
    for v in range(m): t*=sgn([ [q[v] for q in Qi].index(Pi[a][v]) for a in range(k)])
    bad+= s!=t; cnt+=1; signs[t]+=1
print("(A) sign relation: failures",bad,"of",cnt,"; signs seen",signs)
fail=0; tot=0; nz=[]
for hb,hg in ((2,2),(3,2),(3,3),(2,3),(4,2)):
    h=hb+hg
    for rho in itertools.permutations(range(h)):    # outputs 0..hb-1 of beta, hb.. of gamma -> inputs
        x=sum(rho[y]>=hb for y in range(hb)); e=0
        for g in itertools.permutations(range(hb)):
            for d in itertools.permutations(range(hg)):
                f=lambda i: rho[g[i]] if i<hb else rho[hb+d[i-hb]]
                i=0;c=0
                while True:
                    i=f(i);c+=1
                    if i==0: break
                if c==h: e+=sgn(g)
        tot+=1
        if x>=2 and e!=0: fail+=1
        if x==1 and e!=0: nz.append(e)
print("(B) structures",tot,"failures for x>=2:",fail,"; x=1 gives nonzero values in",len(nz),"cases")
def Idet(k,m): # prod Gamma(m+i)/Gamma(i)
    r=1
    for i in range(1,k+1): r*=F(math.factorial(m+i-1),math.factorial(i-1))
    return r
def Iper2(m):  # k=2: E|z1 z4+z2 z3|^{2m} = sum_a binom(m,a)^2 (a!)^2 ((m-a)!)^2 = (m!)^2 (m+1)
    return math.factorial(m)**2*(m+1)
print("(C) k=2 ratio det/per (must be 1):",Idet(2,9)/Iper2(9))
for k in (4,6,8,10,16):
    m=1000
    lp=2*m*math.lgamma(k+1)+k*m*(math.log(m)-1-math.log(k))+(k-.5)*math.log(2*math.pi*m)-.5*math.log(k)-(k-1)**2/2*math.log(1-1/(k-1)**2)
    ld=sum(math.lgamma(m+i)-math.lgamma(i) for i in range(1,k+1))
    print("k=%d m=1000: log10(E|det|^2m / E|per|^2m) = %.1f"%(k,(ld-lp)/math.log(10)))
