// D_m / (L_m (e/m)^{floor(m/2)}) by sequential importance sampling: M uniform perfect matching of the current graph G,
// then M' uniform among the perfect matchings of G\M such that M u M' is a Hamilton cycle. Weight = prod Z(G) * cyc(G\M; M).
// Usage: estimate m seconds seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <chrono>
using namespace std; typedef unsigned U; mt19937_64 R; double unif(){return (R()>>11)*0x1.0p-53;}
int m; vector<double> f; vector<double> g; 
int main(int c,char**v){ m=atoi(v[1]); double lim=atof(v[2]); R.seed(atoi(v[3])); f.resize(1u<<m); g.assign((size_t)(1u<<m)*m,0); double L[12]={1,1,2,12,576,161280,812851200.0,61479419904000.0,108776032459082956800.0,5524751496156892842531225600.0,9982437658213039871725064756920320000.0,776966836171770144107444346734230682311065600000.0};
 auto t0=chrono::steady_clock::now(); double s=0,s2=0; long K=0; int n=1<<m; int h=m/2;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<lim){ vector<U> A(m,n-1); double w=1; 
  for(int i=0;i<h&&w>0;i++){ // matching: f[T]=number of ways to match rows popcount(T).. with columns outside T
   f[n-1]=1; for(int T=n-2;T>=0;T--){ int r=__builtin_popcount(T); double x=0; for(U q=A[r]&~T;q;q&=q-1) x+=f[T|(q&-q)]; f[T]=x; }
   w*=f[0]; if(f[0]==0)break; vector<int>M(m); int T=0; for(int r=0;r<m;r++){ double u=unif()*f[T]; int pick=-1; for(U q=A[r]&~T;q;q&=q-1){ int y=__builtin_ctz(q); pick=y; u-=f[T|1<<y]; if(u<0)break; } M[r]=pick; T|=1<<pick; }
   vector<int> I(m); for(int r=0;r<m;r++){A[r]&=~(1u<<M[r]); I[M[r]]=r;}
   // cyclic permutations: successor of row r is I[y], y in A[r]. arcs
   vector<U> B(m,0); for(int r=0;r<m;r++)for(U q=A[r];q;q&=q-1) B[r]|=1u<<I[__builtin_ctz(q)];
   // g[S][x]: number of ways to go from x through all rows outside S and back to 0, S visited (contains 0 and x)
   for(int S=n-1;S>=1;S-=2) for(int x=0;x<m;x++) if(S>>x&1){ double z=0; if(S==n-1) z=(B[x]&1); else for(U q=B[x]&~S;q;q&=q-1){int y=__builtin_ctz(q); z+=g[(size_t)(S|1<<y)*m+y];} g[(size_t)S*m+x]=z; }
   double cy=g[(size_t)1*m+0]; w*=cy; if(cy==0)break; int S=1,x=0; while(S!=n-1){ double u=unif()*g[(size_t)S*m+x]; int pick=-1; for(U q=B[x]&~S;q;q&=q-1){int y=__builtin_ctz(q); double z=g[(size_t)(S|1<<y)*m+y]; if(z==0)continue; pick=y; u-=z; if(u<0)break;} A[x]&=~(1u<<M[pick]); S|=1<<pick; x=pick; } A[x]&=~(1u<<M[0]); }
  s+=w; s2+=w*w; K++; }
 double e=s/K, sd=sqrt((s2/K-e*e)/K); double ref=(m<=11?L[m]:exp(5.0/6-m/2.0+3*m*lgamma(m+1.0)-lgamma(m*(double)m+1)))*pow(exp(1.0)/m,h);
 printf("m=%d samples=%ld D/(L(e/m)^{[m/2]}) = %.5f +- %.5f %s\n",m,K,e/ref,sd/ref,m<=11?"(exact L_m)":"(asymptotic L_m)"); }
