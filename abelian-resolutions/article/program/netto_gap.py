# Spectral gap of the pair chain for the Steiner systems of order 3p (Netto systems in the 3 fibres, x+y+z=0 across).
# Exact construction; norms by the Lanczos method with full reorthogonalisation on the orthogonal complement (fixed seed).
# The number in parentheses is the Lanczos residual: some eigenvalue is at most this far from the value printed.
# The class h=2 is the class h=1 with the two points of each pair exchanged.
import numpy as np, time
rng=np.random.default_rng(1); t0=time.time()
for p in (7,19,31,43,67,79):
    w=next(w for w in range(2,p) if (w*w-w+1)%p==0); wi=pow(w,-1,p); sq={x*x%p for x in range(1,p)}
    assert p%12==7 and p-1 not in sq and w not in sq
    fac=np.array([0]+[w if u in sq else wi for u in range(1,p)])
    N=3*p; a=np.arange(N)%p; i=np.arange(N)//p
    O=np.zeros((N,N),int)                    # O[z,x] = third point
    for z in range(N):
        same=i==i[z]; u=(a-a[z])%p
        O[z]=np.where(same,(a[z]+fac[u]*u)%p+p*i[z],(-a-a[z])%p+p*((-i-i[z])%3))
    off=~np.eye(N,dtype=bool)
    assert (O[off]==O.T[off]).all() and all(O[z,O[z,x]]==x for z in range(N) for x in range(N) if x!=z)   # Steiner triple system
    lab=(i[:,None]-i[None,:])%3; cls=[off&(lab==h) for h in range(2)]
    def T(F):
        G=np.zeros((N,N))
        for z in range(N):
            H=F[np.ix_(O[z],O[z])].T.copy(); H[z,:]=0; H[:,z]=0; G+=H     # G(x,y) += F(z.y, z.x)
        G[~off]=0; return G/(N-2)
    out=[]
    for c in cls:
        def proj(F): F=np.where(c,F,0); return np.where(c,F-F.sum()/c.sum(),0)
        steps=70 if p<60 else 45
        F=proj(rng.standard_normal((N,N))); Q=[(F/np.linalg.norm(F)).ravel()]; al=[]; be=[]; ritz=[]
        for k in range(steps):
            v=proj(T(Q[-1].reshape(N,N))).ravel(); al.append(v@Q[-1]); B=np.array(Q)
            for _ in range(2): v-=B.T@(B@v)
            be.append(np.linalg.norm(v)); ev,U=np.linalg.eigh(np.diag(al)+np.diag(be[:-1],1)+np.diag(be[:-1],-1)); q=abs(ev).argmax(); ritz.append((abs(ev[q]),be[-1]*abs(U[-1,q])))
            if be[-1]<1e-10: break
            Q.append(v/be[-1])
        out.append(ritz[-1])
    # chain on differences inside a fibre
    M=np.zeros((p-1,p-1))
    for d in range(1,p):
        for u in range(1,p):
            if u!=d: M[d-1,(fac[(u-d)%p]*((u-d)%p)-fac[u]*u)%p-1]+=1/(p-2)
    s=np.linalg.svd(M-1/(p-1),compute_uv=False)[0]
    print(f'p={p:3d} N={N:3d}: norm of T on the classes h=0,1: '+' '.join(f'{x:.4f} ({y:.0e})' for x,y in out)+f'   differences in a fibre: {s:.4f}   {time.time()-t0:.0f}s',flush=True)
