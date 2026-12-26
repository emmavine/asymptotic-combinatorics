# Checks, for n <= 6, of exact identities used in the second part of the paper.
import itertools, math, random
from fractions import Fraction as Fr
from collections import Counter, defaultdict
random.seed(3)
def regs(n,j):
    rows=list(itertools.combinations(range(n),j)); out=[]
    def rec(i,cap,cur):
        if i==n: out.append(tuple(cur)); return
        for r in rows:
            if all(cap[y] for y in r):
                for y in r: cap[y]-=1
                cur.append(r); rec(i+1,cap,cur); cur.pop()
                for y in r: cap[y]+=1
    rec(0,[j]*n,[]); return out
def col_list(G,n,j):   # ordered decompositions of G into perfect matchings
    if j==0: return 1
    s=0; R=[set(r) for r in G]
    def pm(i,used,M):
        if i==n: yield tuple(M); return
        for y in R[i]:
            if y not in used:
                used.add(y); M.append(y); yield from pm(i+1,used,M); M.pop(); used.discard(y)
    return sum(col_list(tuple(tuple(sorted(R[x]-{M[x]})) for x in range(n)),n,j-1) for M in list(pm(0,set(),[])))
# (1) two-edge centred moments: adjacent -pq/(n-1), disjoint pq/(n-1)^2
for n,j in ((4,2),(5,2),(5,3)):
    A=regs(n,j); p=Fr(j,n); q=1-p
    def E(e,f): return Fr(sum(((e[1] in G[e[0]])-p)*((f[1] in G[f[0]])-p) for G in A),1)/len(A)
    assert E((0,0),(0,1))==-p*q/(n-1) and E((0,0),(1,0))==-p*q/(n-1) and E((0,0),(1,1))==p*q/(n-1)**2
print("centred second moments: ok")
# (2) sum_G Col(G)^2 = number of (pi, rho, beta) with equal cell sizes and no repeated edge
def cells(n,k):
    S=list(itertools.permutations(range(k))); tot=0; Ik=0; by=defaultdict(list)
    for pi in itertools.product(S,repeat=n):
        m=Counter((i,s[i]) for s in pi for i in range(k)); by[tuple(sorted(m.items()))].append(pi)
    for m,L in by.items():
        w=1
        for _,c in m: w*=math.factorial(c)
        Ik+=w*len(L)**2
        for pi in L:
            for rho in L:
                keys=[c for c,_ in m]
                SL=[[x for x in range(n) if pi[x][i]==j] for i,j in keys]; TR=[[y for y in range(n) if rho[y][i]==j] for i,j in keys]
                def rec(a,used):
                    if a==len(keys): return 1
                    s=0
                    for t in itertools.permutations(TR[a]):
                        E={(x,y) for x,y in zip(SL[a],t)}
                        if not (E&used): s+=rec(a+1,used|E)
                    return s
                tot+=rec(0,frozenset())
    return tot,Ik
for n,k in ((2,2),(3,2),(4,2),(3,3)):
    t,I=cells(n,k); s=sum(col_list(G,n,k)**2 for G in regs(n,k)); assert t==s; print("cells n=%d k=%d: sum Col^2 = %d, I_k = %d"%(n,k,s,I))
# (3) two blocks: P((sigma,tau) maps no edge of H' into H), exact, against exp(-b^2)
def prob(n,H,Hp):
    HS=[set(r) for r in H]; c=0; P=list(itertools.permutations(range(n)))
    for s in P:
        bad=[set() for _ in range(n)]               # forbidden tau(y)
        for x in range(n):
            for y in Hp[x]: bad[y]|=HS[s[x]]
        f={0:1}
        for y in range(n):
            g=defaultdict(int)
            for u,v in f.items():
                for z in range(n):
                    if not u>>z&1 and z not in bad[y]: g[u|1<<z]+=v
            f=g
        c+=f.get((1<<n)-1,0)
    return c/len(P)**2
for n in (4,5,6):
    for b in (1,2):
        A=regs(n,b); vals=[prob(n,random.choice(A),random.choice(A)) for _ in range(4)]
        print("two blocks n=%d b=%d: P e^{b^2} in [%.3f, %.3f]"%(n,b,min(vals)*math.exp(b*b),max(vals)*math.exp(b*b)))
# (4) W_H(t) = E R_B(t/X), X ~ Gamma(n+1, rate n): coefficients W_k = n^k/(n)_k [z^k] R_B, B = Y/n ; and W_H(1) = Z/(n! p^n)
n,j=5,2; G=random.choice(regs(n,j)); p=Fr(j,n); Y=[[(1/p if y in G[x] else 0)-1 for y in range(n)] for x in range(n)]
def rk(k):
    return sum(math.prod(Y[x][y] for x,y in zip(X,T)) for X in itertools.combinations(range(n),k) for T in itertools.permutations(range(n),k))
W=[Fr(0)]*(n+1)
for s in itertools.permutations(range(n)):
    c=[Fr(1)]
    for x in range(n):
        d=[Fr(0)]*(len(c)+1)
        for i,v in enumerate(c): d[i]+=v; d[i+1]+=v*Y[x][s[x]]
        c=d
    for i,v in enumerate(c): W[i]+=v/math.factorial(n)
ff=lambda k: math.prod(range(n-k+1,n+1))
assert all(W[k]==Fr(rk(k))/ff(k) for k in range(n+1))
Z=sum(all(s[x] in G[x] for x in range(n)) for s in itertools.permutations(range(n))); assert sum(W)==Z/(math.factorial(n)*p**n)
print("polynomial and Gamma identities: ok")
# (5) angular integral for k = 3 at x = J against (pi (k-1)/n)^((k-1)^2/2) k^(k-1)
import numpy as np
K=48; g=np.exp(1j*2*np.pi*np.arange(K)/K)
a,b,c,d=np.meshgrid(g,g,g,g,indexing='ij',sparse=True)   # rows/columns 2,3 ; first row and column = 1
per3=(a*d+b*c+ (c+ d) + (a+b))                          # per [[1,1,1],[1,a,b],[1,c,d]] = (ad+bc)+(d+c)+(b+a)
r=np.abs(per3)/6
for n in (10,20,40,80):
    T=(r**(2*n)).mean()*(2*np.pi)**4; print("Theta(J), k=3, n=%d: ratio to the Gaussian value %.4f"%(n,T/((2*np.pi/n)**2*9)))
# (6) Var of sum theta_{i,pi(i)} = |double centring|^2/(k-1), determinant k^{-2(k-1)}
for k in (3,4):
    th=np.random.default_rng(1).normal(size=(k,k)); S=[sum(th[i,s[i]] for i in range(k)) for s in itertools.permutations(range(k))]
    P=np.eye(k)-1/k; assert abs(np.var(S)-np.sum((P@th@P)**2)/(k-1))<1e-12
    Q=P[1:,1:]; assert abs(np.linalg.det(np.kron(Q,Q))-k**(-2.0*(k-1)))<1e-12
print("variance and determinant: ok")
