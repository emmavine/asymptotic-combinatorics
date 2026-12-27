// rho_j = y_j/(z_j z_{j-1}) for uniform j-regular bipartite graphs on m+m vertices (switching chain), y_j = mean number of ordered pairs
// of disjoint perfect matchings of G whose union is a Hamilton cycle. Prints m*rho_j/e. Usage: rho m j seconds seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <chrono>
using namespace std; typedef unsigned U; mt19937_64 R; int rn(int k){return R()%k;} double un(){return (R()>>11)*0x1.0p-53;} int m; vector<double>f,g;
double perm(const vector<U>&A){int n=1<<m;f[n-1]=1;for(int T=n-2;T>=0;T--){int r=__builtin_popcount(T);double x=0;for(U q=A[r]&~T;q;q&=q-1)x+=f[T|(q&-q)];f[T]=x;}return f[0];}
void sw(vector<U>&A,int t){while(t--){int a=rn(m),b=rn(m);if(a==b)continue;U x=A[a]&~A[b],y=A[b]&~A[a];if(!x)continue;int i=rn(__builtin_popcount(x)),j=rn(__builtin_popcount(y));while(i--)x&=x-1;while(j--)y&=y-1;U s=(x&-x)|(y&-y);A[a]^=s;A[b]^=s;}}
int main(int c,char**v){m=atoi(v[1]);int j=atoi(v[2]);double lim=atof(v[3]);R.seed(atoi(v[4]));int n=1<<m;f.resize(n);g.resize((size_t)n*m);vector<U>A(m,0),B(m,0);for(int i=0;i<m;i++){for(int s=0;s<j;s++)A[i]|=1u<<((i+s)%m);for(int s=0;s<j-1;s++)B[i]|=1u<<((i+s)%m);}sw(A,20000);sw(B,20000);
 double sy=0,sz=0,sb=0,y2=0,z2=0,b2=0,yz=0;long K=0;auto t0=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<lim){sw(A,60*m);sw(B,60*m);double zb=perm(B);double z=perm(A);vector<int>M(m),I(m);int T=0;for(int r=0;r<m;r++){double u=un()*f[T];int p=-1;for(U q=A[r]&~T;q;q&=q-1){int y=__builtin_ctz(q);p=y;u-=f[T|1<<y];if(u<0)break;}M[r]=p;I[p]=r;T|=1<<p;}
  vector<U>C(m,0);for(int r=0;r<m;r++)for(U q=A[r]&~(1u<<M[r]);q;q&=q-1)C[r]|=1u<<I[__builtin_ctz(q)];
  for(int S=n-1;S>=1;S-=2)for(int x=0;x<m;x++)if(S>>x&1){double w=0;if(S==n-1)w=C[x]&1;else for(U q=C[x]&~S;q;q&=q-1){int y=__builtin_ctz(q);w+=g[(size_t)(S|1<<y)*m+y];}g[(size_t)S*m+x]=w;}
  double y=z*g[m];sy+=y;sz+=z;sb+=zb;y2+=y*y;z2+=z*z;b2+=zb*zb;yz+=y*z;K++;}
 double r=sy/sz/(sb/K);double vr=(y2/K/(sy/K)/(sy/K)+z2/K/(sz/K)/(sz/K)-2*yz/K/(sy/K)/(sz/K)+b2/K/(sb/K)/(sb/K)-1)/K;printf("m=%d j=%d K=%ld  m*rho/e = %.5f +- %.5f\n",m,j,K,m*r/exp(1.0),m*r/exp(1.0)*sqrt(vr));}
