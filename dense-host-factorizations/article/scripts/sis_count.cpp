// Objectif : compter les 1-factorisations ORDONNEES d'un graphe g-regulier (N<=26).
// Modes : "mc  nsamples seed" (tirage sequentiel pondere, sans biais), "exact" (memoisation), "z" (couplages parfaits).
// Entree stdin : N g puis N masques d'adjacence. Date : 2026-12-24.
// Sortie mc : moyenne, erreur-type (absolues), part du plus grand poids, fraction de poids nuls.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <array>
#include <random>
#include <unordered_map>
using namespace std;
typedef unsigned u32; typedef array<u32,26> G;
static int N; static double* memo; static vector<u32> touched;
static double haf(const G& a, u32 m){            // couplages parfaits de a restreint a m
    if(!m) return 1.0;
    if(memo[m]>=0) return memo[m];
    int v=__builtin_ctz(m); u32 r=m&(m-1); double s=0;
    for(u32 nb=a[v]&r;nb;nb&=nb-1) s+=haf(a,r&~(nb&-nb));
    memo[m]=s; touched.push_back(m); return s;
}
static void reset(){ for(u32 m:touched) memo[m]=-1; touched.clear(); }
static double two(const G& a){                    // 2-regulier : 2^cycles si tous pairs
    u32 left=(1u<<N)-1; double r=1;
    while(left){ int s=__builtin_ctz(left),p=s,c=__builtin_ctz(a[s]),len=1; left&=~(1u<<s);
        while(c!=s){ left&=~(1u<<c); int nx=__builtin_ctz(a[c]&~(1u<<p)); p=c;c=nx;len++; }
        if(len&1) return 0; r*=2; }
    return r;
}
static double tail(G& a,u32 m,int d,int*mu,int*mv,int k,G& b){ // somme sur les couplages M de a de tail(a-M,d-1)
    if(!m){ G h=b; for(int i=0;i<k;i++){h[mu[i]]&=~(1u<<mv[i]); h[mv[i]]&=~(1u<<mu[i]);}
        if(d-1==2) return two(h);
        G h2=h; return tail(h2,(1u<<N)-1,d-1,mu+N/2,mv+N/2,0,h2); }
    int v=__builtin_ctz(m); u32 r=m&(m-1); double s=0;
    for(u32 nb=a[v]&r;nb;nb&=nb-1){ int u=__builtin_ctz(nb); mu[k]=v;mv[k]=u; s+=tail(a,r&~(1u<<u),d,mu,mv,k+1,b); }
    return s;
}
static double small_exact(G a,int d){
    if(d==1) return 1; if(d==2) return two(a);
    static int mu[26*8],mv[26*8]; G b=a; return tail(a,(1u<<N)-1,d,mu,mv,0,b);
}
struct H{ size_t operator()(const G&a)const{ size_t h=1469598103934665603ULL; for(int i=0;i<N;i++){h^=a[i]; h*=1099511628211ULL; h^=h>>29;} return h; } };
static unordered_map<G,long double,H> mem;
static long double unord(G a,int d);
static void rec(G& a,G& cur,u32 m,int d,long double& s){
    if(!m){ s+=unord(cur,d-1); return; }
    int v=__builtin_ctz(m); u32 r=m&(m-1);
    for(u32 nb=a[v]&r;nb;nb&=nb-1){ int u=__builtin_ctz(nb);
        cur[v]&=~(1u<<u); cur[u]&=~(1u<<v); rec(a,cur,r&~(1u<<u),d,s); cur[v]|=1u<<u; cur[u]|=1u<<v; }
}
static long double unord(G a,int d){             // factorisations non ordonnees
    if(d==0) return 1; if(d==1) return 1; if(d==2) return two(a)/2;
    auto it=mem.find(a); if(it!=mem.end()) return it->second;
    if(mem.size()>30000000){ fprintf(stderr,"memory limit\n"); exit(2); }
    long double s=0; int u=__builtin_ctz(a[0]); G cur=a; cur[0]&=~(1u<<u); cur[u]&=~1u;
    rec(a,cur,((1u<<N)-1)&~1u&~(1u<<u),d,s);     // couplages contenant l'arete (0,u)
    mem[a]=s; return s;
}
int main(int argc,char**argv){
    int g; if(scanf("%d %d",&N,&g)!=2) return 1; G A{}; for(int i=0;i<N;i++) if(scanf("%u",&A[i])!=1) return 1;
    u32 all=(1u<<N)-1;
    memo=(double*)malloc(sizeof(double)<<N); for(size_t i=0;i<(size_t)1<<N;i++) memo[i]=-1;
    if(!strcmp(argv[1],"z")){ printf("%.17g\n",haf(A,all)); return 0; }
    if(!strcmp(argv[1],"exact")){ long double r=unord(A,g); for(int i=2;i<=g;i++) r*=i; printf("%.0Lf\n",r); return 0; }
    long n=atol(argv[2]); mt19937_64 rng(strtoull(argv[3],0,10)); uniform_real_distribution<double> U(0,1);
    int d0=4; double mean=0,m2=0,mx=0,sum=0; long zeros=0;
    for(long t=1;t<=n;t++){
        G a=A; double w=1;
        for(int d=g; d>d0; d--){
            reset(); double Z=haf(a,all); if(Z==0){w=0;break;} w*=Z;
            u32 m=all; G nx=a;
            while(m){ int v=__builtin_ctz(m); u32 r=m&(m-1); double x=U(rng)*haf(a,m); int pick=-1;
                for(u32 nb=a[v]&r;nb;nb&=nb-1){ int u=__builtin_ctz(nb); double c=haf(a,r&~(1u<<u)); if(c>0){pick=u; x-=c; if(x<=0) break;} }
                nx[v]&=~(1u<<pick); nx[pick]&=~(1u<<v); m=r&~(1u<<pick); }
            a=nx;
        }
        if(w>0) w*=small_exact(a, g<d0?g:d0);
        if(w==0) zeros++;
        double dl=w-mean; mean+=dl/t; m2+=dl*(w-mean); sum+=w; if(w>mx) mx=w;
    }
    printf("%.12g %.12g %.6g %.6g\n",mean,sqrt(m2/(n-1)/n),mx/sum,(double)zeros/n);
}
