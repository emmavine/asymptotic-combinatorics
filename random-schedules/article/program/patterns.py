"""psi(E')=|V'|+|C'|-|E'| over all edge subsets, and automorphisms, for small coloured patterns."""
from itertools import combinations, permutations
def analyse(name, col):   # col: dict edge(frozenset)->colour
    E=list(col); V=sorted(set(v for e in E for v in e)); mn=10**9; bad=0
    for k in range(1,len(E)+1):
        for S in combinations(E,k):
            p=len(set(v for e in S for v in e))+len(set(col[e] for e in S))-k
            if k<len(E): mn=min(mn,p)
            else: full=p
    aut=0
    for perm in permutations(V):
        f=dict(zip(V,perm)); th={}; ok=True
        for e in E:
            g=frozenset(f[v] for v in e)
            if g not in col or th.setdefault(col[e],col[g])!=col[g]: ok=False;break
        if ok and len(set(th.values()))==len(th): aut+=1
    print(name,'psi(P)=',full,'min over proper subsets=',mn,'aut=',aut)
F=frozenset
analyse('C4 bicoloured',{F((0,1)):0,F((1,2)):1,F((2,3)):0,F((3,0)):1})
analyse('C6 bicoloured',{F((i,(i+1)%6)):i%2 for i in range(6)})
analyse('K4 factorised',{F((0,1)):0,F((2,3)):0,F((0,2)):1,F((1,3)):1,F((0,3)):2,F((1,2)):2})
analyse('K33 latin',{F((i,3+k)):(i+k)%3 for i in range(3) for k in range(3)})
