// Exact number HD of Hamiltonian decompositions of K_{m,m} (unordered, unoriented cycles; a perfect matching is left over if m is odd).
// Method: the cycle through a fixed edge is chosen first. Bit masks; OpenMP. Usage: exact_count m
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
using namespace std; typedef unsigned U; typedef long long ll; int m; typedef array<U,16> G; // G[x]: neighbours (right) of left vertex x
struct S{ G a; ll cnt; vector<G>*out; bool last;
 // cycle through left x0 and right y0 (edge x0y0 used first): path x0 - y0 - ... - back to x0
 void dfs(int x0,int y,U usedL,U usedR,int depth){ // at right vertex y
  if(depth==m){ if(a[x0]>>y&1){ a[x0]&=~(1u<<y); emit(); a[x0]|=1u<<y; } return; }
  for(int x=0;x<m;x++) if(!(usedL>>x&1)&&(a[x]>>y&1)){ a[x]&=~(1u<<y); U q=a[x]&~usedR; while(q){ int z=__builtin_ctz(q); q&=q-1; a[x]&=~(1u<<z); dfs(x0,z,usedL|1u<<x,usedR|1u<<z,depth+1); a[x]|=1u<<z; } a[x]|=1u<<y; } }
 void emit(){ if(out) out->push_back(a); else cnt+= last? single(a):1; }
 static int single(const G&a){ // is the 2-regular graph a a single cycle
  int x=0,y=__builtin_ctz(a[0]),n=0; do{ int w=-1; for(int t=0;t<m;t++) if(t!=x&&(a[t]>>y&1)){w=t;break;} x=w; y=__builtin_ctz(a[x]&~(1u<<y)); n++; }while(x!=0); return n==m; }
 void cycles(){ int y0=__builtin_ctz(a[0]); a[0]&=~(1u<<y0); dfs(0,y0,1u,1u<<y0,1); a[0]|=1u<<y0; } };
int deg(const G&a){return __builtin_popcount(a[0]);}
ll count(const G&a){ int d=deg(a); if(d==2) return S::single(a); if(d==3){ // choose the cycle; the rest is a perfect matching: sum over cycles through edge or not
   S s; s.a=a; s.cnt=0; s.out=0; s.last=false; ll t=0; G b=a; // cycles avoiding none: count all cycles of a cubic graph through left vertex 0: pairs of edges at 0
   U q=a[0]; while(q){ int y0=__builtin_ctz(q); q&=q-1; s.a[0]&=~(1u<<y0); s.dfs(0,y0,1u,1u<<y0,1); } return t+s.cnt; }
 if(d%2==0){ S s; s.a=a; s.cnt=0; if(d==4){ s.out=0; s.last=true; s.cycles(); return s.cnt; } vector<G> v; s.out=&v; s.cycles(); ll t=0; for(auto&g:v) t+=count(g); return t; }
 return -1; }
int main(int c,char**v){ m=atoi(v[1]); G K; K.fill(0); for(int x=0;x<m;x++) K[x]=(1u<<m)-1; ll f=1,g=1; for(int i=2;i<=m;i++)f*=i; g=f/m; ll mult;
 if(m%2){ for(int x=0;x<m;x++) K[x]&=~(1u<<x); mult=f; } // remove the left-over matching M_0 = identity
 else { for(int x=0;x<m;x++) K[x]&=~((1u<<x)|(1u<<((x+1)%m))); mult=f*g/2/(m/2); } // the cycle through a fixed edge: f*g/2 cycles, a fraction 2/m of them contains it
 if(m==4){ printf("m=4 HD=%lld\n",mult*count(K)); return 0; }
 vector<G> L; S s; s.a=K; s.cnt=0; s.out=&L; s.cycles(); ll t=0;
 #pragma omp parallel for reduction(+:t) schedule(dynamic,64)
 for(long i=0;i<(long)L.size();i++) t+=count(L[i]);
 printf("m=%d HD=%lld (first cycles: %zu)\n",m,mult*t,L.size()); }
