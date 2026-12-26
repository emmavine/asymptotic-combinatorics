// r(L', L'^sigma) for the conjugates sigma of a random isotope L' of L. Prints (mean - (1-1/e) n^2)/n and variance/n^2.
// kinds: T (transpose), RS (rows-symbols), CS, C3 (a 3-cycle). Usage: conj samples seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <numeric>
#include <string>
using namespace std; typedef vector<int> Sq; mt19937_64 rng;
Sq cyc(int n){Sq L(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)L[i*n+j]=(i+j)%n;return L;}
Sq el(int n){Sq L(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)L[i*n+j]=i^j;return L;}
Sq jm(int n,long k){ vector<signed char> c((size_t)n*n*n,0); auto C=[&](int x,int y,int z)->signed char&{return c[((size_t)x*n+y)*n+z];};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)C(i,j,(i+j)%n)=1; bool pr=true;int ix=0,iy=0,iz=0; auto R=[&](int m){return (int)(rng()%m);};
 while(k>0||!pr){int x,y,z,a,b,d; if(pr){do{x=R(n);y=R(n);z=R(n);}while(C(x,y,z)); for(a=0;C(a,y,z)!=1;a++);for(b=0;C(x,b,z)!=1;b++);for(d=0;C(x,y,d)!=1;d++);}
  else{x=ix;y=iy;z=iz;int t=R(2);for(a=0;;a++)if(C(a,y,z)==1&&t--==0)break;t=R(2);for(b=0;;b++)if(C(x,b,z)==1&&t--==0)break;t=R(2);for(d=0;;d++)if(C(x,y,d)==1&&t--==0)break;}
  C(x,y,z)++;C(x,b,d)++;C(a,y,d)++;C(a,b,z)++;C(a,y,z)--;C(x,b,z)--;C(x,y,d)--;C(a,b,d)--; if(C(a,b,d)<0){pr=false;ix=a;iy=b;iz=d;}else pr=true; if(pr)k--;}
 Sq L(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int s=0;s<n;s++)if(C(i,j,s)==1)L[i*n+j]=s;return L;}
void run(const char*name,const Sq&L,int n,long N){ vector<int>al(n),be(n),ga(n);vector<long>seen(n*n,0);iota(al.begin(),al.end(),0);be=ga=al; long stamp=0; const char*kn[4]={"T","RS","CS","C3"}; double s1[4]={0},s2[4]={0},s3[4]={0}; Sq M(n*n),K(n*n);
 for(long t=0;t<N;t++){ shuffle(al.begin(),al.end(),rng);shuffle(be.begin(),be.end(),rng);shuffle(ga.begin(),ga.end(),rng); for(int x=0;x<n;x++)for(int y=0;y<n;y++)M[x*n+y]=ga[L[al[x]*n+be[y]]];
  for(int k=0;k<4;k++){ for(int x=0;x<n;x++)for(int y=0;y<n;y++){int z=M[x*n+y]; if(k==0)K[y*n+x]=z; else if(k==1)K[z*n+y]=x; else if(k==2)K[x*n+z]=y; else K[y*n+z]=x;}
   stamp++; int r=0; for(int c=0;c<n*n;c++){long&q=seen[M[c]*n+K[c]]; if(q!=stamp){q=stamp;r++;}} double d=(r-(1-exp(-1.0))*n*n)/n; s1[k]+=d;s2[k]+=d*d;s3[k]+=d*d*d; } }
 printf("%-7s n=%3d",name,n); for(int k=0;k<4;k++){double m=s1[k]/N,v=s2[k]/N-m*m,sk=(s3[k]/N-3*m*v-m*m*m)/pow(v,1.5); printf(" | %s mean %+.3f(%.3f) var %.4f(%.4f) sk %+.2f",kn[k],m,sqrt(v/N),v,v*sqrt(2.0/N),sk);} puts(""); fflush(stdout); }
int main(int ac,char**av){long N=atol(av[1]);rng.seed(atoi(av[2])); double e=exp(-1.0),v=e-2*e*e; printf("samples %ld seed %s; limits: T mean %.4f var 2v=%.4f, with rho=1: %.4f; others v=%.4f, C3 with rho=1: %.4f\n",N,av[2],-exp(-1.5),2*v,2*v+e*e,v,v+e*e/2);
 for(int n:{31,63,127})run("Z_n",cyc(n),n,N); for(int n:{32,64,128})run("F_2^d",el(n),n,N); for(int n:{30,60})for(int i=0;i<2;i++)run("random",jm(n,(long)n*n*n),n,N); }
