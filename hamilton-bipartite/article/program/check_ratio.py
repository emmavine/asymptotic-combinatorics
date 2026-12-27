# Exact values of rho_j = y_j/(z_j z_{j-1}). By symmetry, if A_d(F) is the number of d-regular bipartite graphs disjoint from F and N_d = A_d(empty),
# then y_j N_j = n!(n-1)! A_{j-2}(Hamilton cycle) and z_j N_j = n! A_{j-1}(matching), so rho_j = A_{j-2}(H) N_{j-1} / (n A_{j-1}(M) A_{j-2}(M)).
# Checks rho_j = rho_{n+2-j}, and prints n^2 (rho_j n/e - 1) for n/2 <= j <= n.
import itertools, math, sys
from fractions import Fraction as F
from functools import lru_cache
def count(n,d,forb):
    """d-regular 0-1 matrices with zero entries at forb[row]"""
    st={(0,)*n:1}
    for r in range(n):
        free=[c for c in range(n) if c not in forb[r]]
        left=n-1-r; new={}
        for s,v in st.items():
            av=[c for c in free if s[c]<d]
            for ch in itertools.combinations(av,d):
                t=list(s)
                for c in ch: t[c]+=1
                if min(t)+left<d: continue
                t=tuple(t); new[t]=new.get(t,0)+v
        st=new
    return sum(st.values())
for n in range(3,int(sys.argv[1])+1):
    E=[()]*n; M=[(i,) for i in range(n)]; H=[(i,(i+1)%n) for i in range(n)]
    N=[count(n,d,E) for d in range(n+1)]
    Am=[count(n,d,M) for d in range(n)]; Ah=[count(n,d,H) for d in range(n-1)]
    rho={j:F(Ah[j-2]*N[j-1],n*Am[j-1]*Am[j-2]) for j in range(2,n+1)}
    assert all(rho[j]==rho[n+2-j] for j in rho)
    print(n,[round(n*n*(float(rho[j])*n/math.e-1),4) for j in range((n+1)//2,n+1) if j>=2])
