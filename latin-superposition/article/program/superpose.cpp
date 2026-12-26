// Number R of distinct pairs in the superposition of J(x,y) and K(Ux,Vy), U and V uniformly random permutations.
// Prints, for each pair of squares: rho_J, rho_K, the mean of R and its exact value, the variance divided by n^2 with a
// standard error, the limit value, and the skewness and excess kurtosis.   Usage: superpose samples seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <numeric>
#include <string>
using namespace std; typedef vector<int> Sq; mt19937_64 rng;
Sq cyclic(int n){Sq L(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)L[i*n+j]=(i+j)%n;return L;}
Sq elementary(int n){Sq L(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)L[i*n+j]=i^j;return L;}
// Jacobson-Matthews chain, n^3 proper steps from the cyclic square
Sq jm(int n){ vector<signed char> c((size_t)n*n*n,0); auto C=[&](int x,int y,int z)->signed char&{return c[((size_t)x*n+y)*n+z];};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)C(i,j,(i+j)%n)=1; bool pr=true;int ix=0,iy=0,iz=0; long k=(long)n*n*n; auto R=[&](int m){return (int)(rng()%m);};
 while(k>0||!pr){int x,y,z,a,b,d; if(pr){do{x=R(n);y=R(n);z=R(n);}while(C(x,y,z)); for(a=0;C(a,y,z)!=1;a++);for(b=0;C(x,b,z)!=1;b++);for(d=0;C(x,y,d)!=1;d++);}
  else{x=ix;y=iy;z=iz;int t=R(2);for(a=0;;a++)if(C(a,y,z)==1&&t--==0)break;t=R(2);for(b=0;;b++)if(C(x,b,z)==1&&t--==0)break;t=R(2);for(d=0;;d++)if(C(x,y,d)==1&&t--==0)break;}
  C(x,y,z)++;C(x,b,d)++;C(a,y,d)++;C(a,b,z)++;C(a,y,z)--;C(x,b,z)--;C(x,y,d)--;C(a,b,d)--; if(C(a,b,d)<0){pr=false;ix=a;iy=b;iz=d;}else pr=true; if(pr)k--;}
 Sq L(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int s=0;s<n;s++)if(C(i,j,s)==1)L[i*n+j]=s;return L;}
long intercalates(const Sq&L,int n){long c=0;vector<int>pos(n);for(int a=0;a<n;a++){for(int y=0;y<n;y++)pos[L[a*n+y]]=y;for(int b=a+1;b<n;b++)for(int y=0;y<n;y++){int z=pos[L[b*n+y]];if(z>y&&L[b*n+z]==L[a*n+y])c++;}}return c;}
void run(string name,const Sq&J,const Sq&K,int n,long N){ double rj=4.0*intercalates(J,n)/pow(n,3),rk=4.0*intercalates(K,n)/pow(n,3); double D=0,f=1;for(int t=0;t<=n&&t<40;t++){if(t)f*=-1.0/t;D+=f;}
 double mean=n*(double)n*(1-D); vector<int>u(n),v(n),seen(n*n,0);iota(u.begin(),u.end(),0);v=u;double s1=0,s2=0,s3=0,s4=0;
 for(long t=1;t<=N;t++){shuffle(u.begin(),u.end(),rng);shuffle(v.begin(),v.end(),rng);int r=0;for(int x=0;x<n;x++){const int*jr=&J[x*n],*kr=&K[u[x]*n];for(int y=0;y<n;y++){int&q=seen[jr[y]*n+kr[v[y]]];if(q!=t){q=t;r++;}}}double d=(r-mean)/n;s1+=d;s2+=d*d;s3+=d*d*d;s4+=d*d*d*d;}
 s1/=N;s2/=N;s3/=N;s4/=N; double e=exp(-1.0),lim=e-2*e*e+rj*rk*e*e/2; // the mean is known exactly
 printf("%-22s n=%3d rho=%.3f,%.3f  mean/n^2 sim %.5f exact %.5f  var/n^2 %.4f +- %.4f limit %.4f  skew %.2f exkurt %.2f\n",name.c_str(),n,rj,rk,(mean+s1*n)/n/n,mean/n/n,s2,sqrt((s4-s2*s2)/N),lim,s3/pow(s2,1.5),s4/s2/s2-3);fflush(stdout);}
int main(int ac,char**av){long N=atol(av[1]);rng.seed(atoi(av[2]));
 for(int n:{15,31,63,127})run("Z_n, Z_n",cyclic(n),cyclic(n),n,N);
 for(int n:{16,32,64,128})run("F_2^d, F_2^d",elementary(n),elementary(n),n,N);
 for(int n:{16,32,64,128})run("F_2^d, Z_n",elementary(n),cyclic(n),n,N);
 for(int n:{16,32,64}){Sq A=jm(n),B=jm(n);run("random, random",A,B,n,N);run("F_2^d, random",elementary(n),B,n,N);} }
