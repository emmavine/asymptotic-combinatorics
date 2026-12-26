// Exact checks for one fixed square L (all n! permutations W, n<=9) and counts in L (n up to 60).
// (1) transpose: mean of N0 = number of missing pairs (a,b), split into a!=b and a=b; compared with (n^2-1)/e and n e^{-3/2}.
// (2) transpose: factorial moments E(m_ab)_k averaged over a!=b, compared with 1-k/n.
// (3) rows-symbols: exact mean of N0 = n^2 D_n/n!, exact variance.
// (4) rows-symbols: H = sum over p!=q of w(w-1), and sum of w(w-1)(w-2), for tables and random squares.
#include <cstdio>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <numeric>
using namespace std; typedef vector<int> Sq; mt19937_64 rng(5);
Sq cyc(int n){Sq L(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)L[i*n+j]=(i+j)%n;return L;}
Sq el(int n){Sq L(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)L[i*n+j]=i^j;return L;}
Sq jm(int n,long k){ vector<signed char> c((size_t)n*n*n,0); auto C=[&](int x,int y,int z)->signed char&{return c[((size_t)x*n+y)*n+z];};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)C(i,j,(i+j)%n)=1; bool pr=true;int ix=0,iy=0,iz=0; auto R=[&](int m){return (int)(rng()%m);};
 while(k>0||!pr){int x,y,z,a,b,d; if(pr){do{x=R(n);y=R(n);z=R(n);}while(C(x,y,z)); for(a=0;C(a,y,z)!=1;a++);for(b=0;C(x,b,z)!=1;b++);for(d=0;C(x,y,d)!=1;d++);}
  else{x=ix;y=iy;z=iz;int t=R(2);for(a=0;;a++)if(C(a,y,z)==1&&t--==0)break;t=R(2);for(b=0;;b++)if(C(x,b,z)==1&&t--==0)break;t=R(2);for(d=0;;d++)if(C(x,y,d)==1&&t--==0)break;}
  C(x,y,z)++;C(x,b,d)++;C(a,y,d)++;C(a,b,z)++;C(a,y,z)--;C(x,b,z)--;C(x,y,d)--;C(a,b,d)--; if(C(a,b,d)<0){pr=false;ix=a;iy=b;iz=d;}else pr=true; if(pr)k--;}
 Sq L(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int s=0;s<n;s++)if(C(i,j,s)==1)L[i*n+j]=s;return L;}
void ex(const char*nm,const Sq&L,int n){ vector<int>W(n);iota(W.begin(),W.end(),0); vector<int>m(n*n),q(n*n); double N=0,off=0,dg=0,f[5]={0},s=0,s2=0; double E=exp(-1.0);
 do{ fill(m.begin(),m.end(),0);fill(q.begin(),q.end(),0); for(int u=0;u<n;u++)for(int v=0;v<n;v++)m[L[u*n+W[v]]*n+L[v*n+W[u]]]++;
  // rows-symbols: pair (a,b) at (x,y): L(x,y)=a, L(b,y)=Wx
  for(int b=0;b<n;b++)for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(L[b*n+y]==W[x])q[L[x*n+y]*n+b]++;
  int z=0; for(int a=0;a<n;a++)for(int b=0;b<n;b++){int c=m[a*n+b]; if(a==b)dg+=c==0; else{off+=c==0; double p=1;for(int k=1;k<5;k++){p*=c-k+1;f[k]+=p;}} z+=q[a*n+b]==0;} s+=z;s2+=(double)z*z; N++; }while(next_permutation(W.begin(),W.end()));
 double D=1;for(int i=1;i<=n;i++)D=i*D+(i%2?-1:1);double fa=1;for(int i=2;i<=n;i++)fa*=i;
 printf("%-6s n=%d T: missing a!=b %.4f minus (n^2-1)/e = %+.4f ; missing a=b %.4f minus n e^-1.5 = %+.4f ; n^2(E(m)_k-(1-k/n)), k=1..4:",nm,n,off/N,off/N-(n*n-1)*E,dg/N,dg/N-n*exp(-1.5)); for(int k=1;k<5;k++)printf(" %+.2f",n*n*(f[k]/N/(n*(n-1.0))-1+double(k)/n));
 printf(" | RS: mean-exact %.1e var/n^2 %.4f\n",s/N-n*n*D/fa,(s2/N-s/N*s/N)/n/n); fflush(stdout);}
void H(const char*nm,const Sq&L,int n){ // T_{ab}(x)=L(b,y), L(x,y)=a. w via hashing: for each x, and each pair of (a,b),(a',b') with the same value
 vector<int>T((size_t)n*n*n); for(int x=0;x<n;x++)for(int y=0;y<n;y++)for(int b=0;b<n;b++)T[((size_t)L[x*n+y]*n+b)*n+x]=L[b*n+y];
 double h=0,h3=0,mx=0; for(int p=0;p<n*n;p++)for(int q=0;q<n*n;q++)if(p!=q){int w=0;const int*A=&T[(size_t)p*n],*B=&T[(size_t)q*n];for(int x=0;x<n;x++)w+=A[x]==B[x]; h+=w*(w-1.0);h3+=w*(w-1.0)*(w-2.0);mx=max(mx,(double)w);}
 double e2=exp(-2.0); printf("%-6s n=%d H/n^4 %.4f  sum(w)_3/n^5 %.5f  max w %.0f  predicted var/n^2 %.4f\n",nm,n,h/pow(n,4),h3/pow(n,5),mx,exp(-1.0)-2.5*e2+e2/2*h/pow(n,4)); fflush(stdout);}
int main(){ for(int n=5;n<=9;n++){ex("Z_n",cyc(n),n);ex("rand",jm(n,20000),n);if(n<9)ex("rand",jm(n,20000),n);} ex("F_2^3",el(8),8);
 for(int n:{16,30,60}){H("Z_n",cyc(n),n);H("rand",jm(n,(long)n*n*n),n);H("rand",jm(n,(long)n*n*n),n);} }
