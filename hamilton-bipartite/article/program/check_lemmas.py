# (1) R(pi) = k^2 P(sigma and pi*sigma are both k-cycles) = k * int_0^1 prod_i((1-x)^l_i - (-x)^l_i) dx, l = cycle type of pi.
# (2) one pair of rows, cells of a fixed profile: P(single cycle) = Laplacian cofactor / product of the cell sizes.
# (3) quality of the asymptotic formula for the number of Latin squares.
import itertools, math, random
from fractions import Fraction as F
import numpy as np
def cyc(p):
    s=[];seen=set()
    for i in range(len(p)):
        if i not in seen:
            c=0
            while i not in seen: seen.add(i); i=p[i]; c+=1
            s.append(c)
    return tuple(sorted(s))
def R(l):
    P=[F(1)]
    for a in l:
        Q=[F((-1)**i*math.comb(a,i)) for i in range(a+1)]; Q[a]-=(-1)**a
        N=[F(0)]*(len(P)+a)
        for i,x in enumerate(P):
            for j,y in enumerate(Q): N[i+j]+=x*y
        P=N
    return sum(l)*sum(c/(i+1) for i,c in enumerate(P))
ok=True
for k in range(2,8):
    long=[p for p in itertools.permutations(range(k)) if len(cyc(p))==1]; done={}
    for pi in itertools.permutations(range(k)):
        t=cyc(pi)
        if t in done: continue
        n=sum(len(cyc(tuple(pi[s[i]] for i in range(k))))==1 for s in long); done[t]=F(k*k*n,math.factorial(k)); ok&=done[t]==R(t)
print("integral formula, all types k<=7:",ok)
for l in ((60,),(30,30),(2,)*30,(3,)*20,(20,20,20),(1,)*10+(50,)): print(l[:3],"parts",len(l),"R=",float(R(l)))
random.seed(1); k,n=4,24
def prof(): 
    while True:
        t=[(b,c) for b in range(k) for c in range(k) if b!=c]; u=[random.choice(t) for _ in range(n)]
        cu=[[sum(x[z]==b for x in u) for b in range(k)] for z in (0,1)]
        v=[]
        a=[b for b in range(k) for _ in range(cu[0][b])]; d=[b for b in range(k) for _ in range(cu[1][b])]
        for _ in range(500):
            random.shuffle(d)
            if all(x!=y for x,y in zip(a,d)): return u,list(zip(a,d)),cu
u,v,cu=prof(); L=np.zeros((2*k,2*k))
for (b,c) in u: L[k+c,k+c]+=1; L[k+c,b]-=1     # left vertex: from cell (row 2, c) to cell (row 1, b)
for (b,c) in v: L[b,b]+=1; L[b,k+c]-=1
ex=np.linalg.det(L[1:,1:])/np.prod([float(x) for z in cu for x in z]); hit=0; N=200000
S=[[[i for i in range(n) if u[i][z]==b] for b in range(k)] for z in (0,1)]; T=[[[i for i in range(n) if v[i][z]==b] for b in range(k)] for z in (0,1)]
for _ in range(N):
    f=[None]*n; g=[None]*n
    for b in range(k):
        t=T[0][b][:]; random.shuffle(t)
        for i,j in zip(S[0][b],t): f[i]=j
        t=S[1][b][:]; random.shuffle(t)
        for j,i in zip(T[1][b],t): g[j]=i
    x=0;c=0
    while True:
        x=g[f[x]];c+=1
        if x==0:break
    hit+=c==n
print("row pair: exact",ex,"Monte Carlo",hit/N,"+-",math.sqrt(hit)/N)
Ls={7:61479419904000,9:5524751496156892842531225600,10:9982437658213039871725064756920320000,11:776966836171770144107444346734230682311065600000}
for m,x in Ls.items(): print("L_%d / asymptotic = %.4f"%(m,math.exp(math.log(x)-(5/6-m/2+3*m*math.lgamma(m+1)-math.lgamma(m*m+1)))))
