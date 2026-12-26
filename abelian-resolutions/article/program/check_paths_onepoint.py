# Exchange lemma with ONE set of points: lines {x,y,z}, x+y+z=0, in W = F_2^m \ {0}, F_3^d, or Z_n (n odd).
# Word f, d, a, lam, mu, f from u; cells alternate between the two matchings. Seed fixed.
import random, itertools, sys, time
random.seed(20261226)
class Grp:
    def __init__(s,mods,name): s.m=mods; s.name=name; s.zero=tuple([0]*len(mods)); s.n=1; [setattr(s,'n',s.n*q) for q in mods]; s.proj=all(q==2 for q in mods)
    def add(s,*v): return tuple(sum(c)%q for c,q in zip(zip(*v),s.m))
    def neg(s,v): return tuple((-c)%q for c,q in zip(v,s.m))
    def rnd(s): return tuple(random.randrange(q) for q in s.m)
    def ok(s,v): return not (s.proj and v==s.zero)
def third(G,x,y): return G.neg(G.add(x,y))
def data(G,k,nasty):
    while True:
        x=[G.rnd() for _ in range(k)]; y=[G.rnd() for _ in range(k-1)]
        s=G.zero
        for l in range(k-1): s=G.add(s,x[l],G.neg(y[l]))
        y.append(G.add(s,x[-1])); u=[G.rnd() for _ in range(k)]; v=[G.rnd() for _ in range(k)]
        if nasty:  # force small differences: u_l and v_l, or x_l and v_l, related by one fixed element
            c=G.rnd(); v=[G.add(w,c) for w in u] if random.random()<.5 else [G.add(w,c) for w in x]
        a=[third(G,x[l],u[l]) for l in range(k)]; d=[third(G,y[l],v[l]) for l in range(k)]
        P=x+y+u+v+a+d
        if len(set(P))==6*k and all(map(G.ok,P)): return x,y,u,v,a,d
def common(G,x,y):
    # partition into minimal zero-sum subsets of zeta_l=x_l-y_l; mu_l-lam_l=zeta_l, {mu}={lam}
    k=len(x); z=[G.add(x[l],G.neg(y[l])) for l in range(k)]; rest=list(range(k)); lam=[None]*k; mu=[None]*k
    while rest:
        for r in range(1,len(rest)+1):
            S=next((c for c in itertools.combinations(rest,r) if G.add(*[z[l] for l in c],G.zero)==G.zero),None)
            if S: break
        eta=G.rnd()
        for l in S: lam[l]=eta; eta=G.add(eta,z[l]); mu[l]=eta
        rest=[l for l in rest if l not in S]
    assert sorted(lam)==sorted(mu); return lam,mu
def trial(G,k,nasty):
    x,y,u,v,a,d=data(G,k,nasty); lam,mu=common(G,x,y); M1=[];M2=[]
    for l in range(k):
        f=G.rnd(); w=u[l]; M1.append((x[l],u[l],a[l])); M2.append((y[l],v[l],d[l]))
        for r,z in enumerate((f,d[l],a[l],lam[l],mu[l],f)):
            w2=third(G,w,z); (M2 if r%2==0 else M1).append((w,z,w2)); w=w2
        assert w==v[l]                      # the path always closes
    p1=[q for e in M1 for q in e]; p2=[q for e in M2 for q in e]
    good=len(set(p1))==len(p1) and len(set(p2))==len(p2) and all(map(G.ok,p1+p2))
    if good:
        assert set(p1)-set(p2)==set(x) and set(p2)-set(p1)==set(y) and not {frozenset(e) for e in M1}&{frozenset(e) for e in M2}
    return good
t=time.time()
for G in [Grp([2]*8,'F_2^8'),Grp([2]*11,'F_2^11'),Grp([3]*5,'F_3^5'),Grp([3]*7,'F_3^7'),Grp([255],'Z_255'),Grp([2187],'Z_2187'),Grp([3,9,27],'Z3xZ9xZ27')]:
    for k in (2,3,4):
        r=[sum(trial(G,k,b) for _ in range(1500))/1500 for b in (False,True)]
        print(f'{G.name:10s} n={G.n:5d} k={k} valid: random {r[0]:.3f}  nasty {r[1]:.3f}   n*(1-rate): {G.n*(1-r[0]):.0f} {G.n*(1-r[1]):.0f}',flush=True)
print('time %.1f'%(time.time()-t))
