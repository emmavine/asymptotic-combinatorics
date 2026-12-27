# P(S in C) for linear forests S of K_{m,m} and a random Hamilton cycle C: formula against enumeration (m=4).
import itertools, math, random
from fractions import Fraction as F
def ham(m):
    L=[]
    for M in itertools.permutations(range(m)):
        for c in itertools.permutations(range(1,m)):
            seq=(0,)+c; N=[0]*m            # M'(next) = M(current)
            for i in range(m): N[seq[(i+1)%m]]=M[seq[i]]
            L.append(frozenset([(x,M[x]) for x in range(m)]+[(x,N[x]) for x in range(m)]))
    return L
def P(m,k,o,e):
    a=m-F(k+o,2); assert a.denominator==1; a=int(a)
    if a==0: return F(2*math.factorial(o-1),math.factorial(m)*math.factorial(m-1))
    return F(2**e*math.factorial(2*m-k-1)*math.factorial(a)*math.factorial(a-1),math.factorial(2*a-1)*math.factorial(m)*math.factorial(m-1))
def shape(S):
    adj={}
    for x,y in S: adj.setdefault(('l',x),[]).append(('r',y)); adj.setdefault(('r',y),[]).append(('l',x))
    if any(len(v)>2 for v in adj.values()): return None
    seen=set(); o=e=0
    for v in adj:
        if v in seen: continue
        st=[v]; comp=set()
        while st:
            w=st.pop()
            if w in comp: continue
            comp.add(w); st+=adj[w]
        seen|=comp; ed=sum(len(adj[w]) for w in comp)//2
        if ed!=len(comp)-1: return None
        if ed%2: o+=1
        else: e+=1
    return len(S),o,e
m=4; H=ham(m); E=[(x,y) for x in range(m) for y in range(m)]; ok=True; random.seed(1)
for k in range(1,8):
    for _ in range(60):
        S=random.sample(E,k); s=shape(S)
        if s is None: continue
        ok&= F(sum(set(S)<=h for h in H),len(H))==P(m,*s)
print("formula for P(S in C), m=4:",ok)
