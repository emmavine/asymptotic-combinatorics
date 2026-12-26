# Checks of exact identities used in the first part of the paper (Section on opposite edges).
# On random Latin rectangles: the formula for R_i(t), the sum of p_3 over the free edges, the formula for Omega,
# the sum of c_A over the free edges, and the increment of V_A.
import random, itertools, math
random.seed(5)
def matching(allowed,n):          # random perfect matching of a bipartite graph (random order augmentation, not uniform)
    m=[-1]*n; inv=[-1]*n
    def aug(x,seen):
        ys=[y for y in allowed[x] if y not in seen]; random.shuffle(ys)
        for y in ys:
            if y in seen: continue
            seen.add(y)
            if inv[y]<0 or aug(inv[y],seen): m[x]=y; inv[y]=x; return True
        return False
    for x in random.sample(range(n),n): assert aug(x,set())
    return m
def test(n,T):
    rows=[]; F=[[None]*n for _ in range(n)]   # F[x][y] = colour or None
    A=set(random.sample(range(T+1),(T+1)//2)); V={}
    def Vi(i,upto):                          # pairs {e, iota_i(e)} in F_upto minus M_i
        M=rows[i]; inv=[0]*n
        for x in range(n): inv[M[x]]=x
        c=0
        for x in range(n):
            for y in range(n):
                k=F[x][y]
                if k is not None and k<upto and k!=i:
                    l=F[inv[y]][M[x]]
                    if l is not None and l<upto and l!=i: c+=1
        assert c%2==0; return c//2
    for t in range(T):
        allowed=[[y for y in range(n) if F[x][y] is None] for x in range(n)]
        M=matching(allowed,n); old=[r for r in range(n)]
        if t>=1:
            G=[[F[x][y] is None for y in range(n)] for x in range(n)]
            NL=[[y for y in range(n) if not G[x][y]] for x in range(n)]; NR=[[x for x in range(n) if not G[x][y]] for y in range(n)]
            K=sum(1 for x,x2 in itertools.combinations(range(n),2) for y,y2 in itertools.combinations(range(n),2) if not(G[x][y] or G[x][y2] or G[x2][y] or G[x2][y2]))
            p3=lambda x,y:sum(1 for b in NL[x] for a in NR[y] if not G[a][b] and a!=x and b!=y)
            S1=sum(p3(x,y) for x in range(n) for y in range(n) if G[x][y]); assert S1==n*t*(t-1)**2-4*K
            W=sum(1 for x in range(n) for y in NL[x] for x2 in range(n) for y2 in NL[x2] if G[x][y2] and G[x2][y])
            assert W==n*n*t*t-2*n*t**3+4*K+2*n*t*t-n*t
            At=[i for i in A if i<t]; inv={i:{rows[i][x]:x for x in range(n)} for i in range(t)}
            cA=lambda x,y:sum(1 for i in At if not G[inv[i][y]][rows[i][x]])
            VA=sum(Vi(i,t) for i in At); assert sum(cA(x,y) for x in range(n) for y in range(n) if G[x][y])==len(At)*(t-1)*n-2*VA
            for i in range(t):
                R=sum(1 for x in range(n) for y in range(n) if G[x][y] and G[inv[i][y]][rows[i][x]]); assert R%2==0
                assert R//2==n*(n-2*t+1)//2+Vi(i,t) if n*(n-2*t+1)%2==0 else 2*(R//2)==n*(n-2*t+1)+2*Vi(i,t)
            YA=sum(1 for i in At for x in range(n) for x2 in range(x+1,n) if M[x2]==rows[i][x] and M[x]==rows[i][x2])
            sc=sum(cA(x,M[x]) for x in range(n))
            Vst=sum(1 for x,x2 in itertools.combinations(range(n),2) if not G[x][M[x2]] and not G[x2][M[x]])
            rows.append(M)
            for x in range(n): F[x][M[x]]=t
            assert sum(Vi(i,t+1) for i in A if i<t+1)==VA+sc+YA+(Vst if t in A else 0)
        else:
            rows.append(M)
            for x in range(n): F[x][M[x]]=t
    return True
for n,T in((7,5),(8,6),(9,6),(10,6)):
    for _ in range(3): test(n,T)
print("identities: all exact checks passed")
