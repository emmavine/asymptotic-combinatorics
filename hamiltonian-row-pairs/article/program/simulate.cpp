// X = number of pairs of rows whose quotient is a single n-cycle.
// simulate jm  n seconds seed : uniformly random Latin squares, Jacobson-Matthews chain (states at visits to proper squares).
// simulate seq n seconds seed : row by row construction, first n/2 rows, each row sampled by a transposition chain.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <cmath>
#include <chrono>
using namespace std; typedef unsigned long long u64; u64 st;
u64 nx(){ st^=st<<13; st^=st>>7; st^=st<<17; return st; } int rn(int k){ return (int)((nx()>>20)%k); }
struct JM{ int n; vector<signed char> t; bool prop; int ir,ic,is;
 JM(int n):n(n),t((size_t)n*n*n,0),prop(true){ for(int i=0;i<n;i++)for(int j=0;j<n;j++) at(i,j,(i+j)%n)=1; }
 inline signed char&at(int r,int c,int s){ return t[((size_t)r*n+c)*n+s]; }
 void step(){ int r,c,s,r1,c1,s1; if(prop){ do{ r=rn(n);c=rn(n);s=rn(n);}while(at(r,c,s)!=0); for(r1=0;at(r1,c,s)!=1;r1++); for(c1=0;at(r,c1,s)!=1;c1++); for(s1=0;at(r,c,s1)!=1;s1++); }
  else{ r=ir;c=ic;s=is; int k; k=rn(2); for(r1=0;;r1++) if(at(r1,c,s)==1){if(!k--)break;} k=rn(2); for(c1=0;;c1++) if(at(r,c1,s)==1){if(!k--)break;} k=rn(2); for(s1=0;;s1++) if(at(r,c,s1)==1){if(!k--)break;} }
  at(r,c,s)++; at(r,c1,s1)++; at(r1,c,s1)++; at(r1,c1,s)++; at(r1,c,s)--; at(r,c1,s)--; at(r,c,s1)--; at(r1,c1,s1)--; prop=(at(r1,c1,s1)!=-1); if(!prop){ir=r1;ic=c1;is=s1;} }
 void run(long k){ while(k>0){ step(); if(prop)k--; } } };
int main(int ac,char**v){ if(ac<5) return 1; bool jm=!strcmp(v[1],"jm"); int n=atoi(v[2]); double lim=atof(v[3]); st=atoi(v[4])*0x9E3779B97F4A7C15ULL|1; for(int i=0;i<99;i++)nx();
 auto t0=chrono::steady_clock::now(); int m=jm?n:n/2; vector<double>X,D; vector<int>L(m*n),I(m*n),p(n); vector<char>F(n*n); JM J(jm?n:2); if(jm) J.run((long)n*n*n);
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<lim){
  if(jm){ J.run((long)2*n*n); for(int r=0;r<n;r++)for(int c=0;c<n;c++){ signed char*q=&J.t[((size_t)r*n+c)*n]; int z=0; while(q[z]!=1)z++; L[r*n+c]=z; I[r*n+z]=c; } }
  else { fill(F.begin(),F.end(),0); for(int t=0;t<m;t++){ for(int i=0;i<n;i++)p[i]=i; for(int i=n-1;i>0;i--)swap(p[i],p[rn(i+1)]); int bad=0; for(int i=0;i<n;i++)bad+=F[i*n+p[i]];
    while(bad){ int i=rn(n); if(!F[i*n+p[i]])continue; int j=rn(n); if(i==j)continue; int o=F[i*n+p[i]]+F[j*n+p[j]],w=F[i*n+p[j]]+F[j*n+p[i]]; if(w<o){swap(p[i],p[j]);bad+=w-o;} }
    long T=(long)(4*n*log((double)n)); for(long k=0;k<T;k++){ int i=rn(n),j=rn(n); if(i!=j&&!F[i*n+p[j]]&&!F[j*n+p[i]])swap(p[i],p[j]); }
    for(int i=0;i<n;i++){ F[i*n+p[i]]=1; L[t*n+i]=p[i]; I[t*n+p[i]]=i; } } }
  int S=0; vector<char>f(n); for(int r=0;r<m;r++){ fill(f.begin(),f.end(),0); int cy=0; for(int x=0;x<n;x++) if(!f[x]){ cy++; int y=x; while(!f[y]){f[y]=1;y=L[r*n+y];} } S+=((n-cy)&1)?-1:1; }
  int h=0; for(int a=0;a<m;a++)for(int b=0;b<a;b++){ int x=0,k=0; const int*Ib=&I[b*n],*La=&L[a*n]; do{ x=Ib[La[x]]; k++; }while(x); h+=(k==n); }
  X.push_back(h); D.push_back((double)S*S/m); }
 int K=X.size(); double mu=0,md=0,m2=0,m3=0,m4=0,cv=0; for(int i=0;i<K;i++){mu+=X[i];md+=D[i];} mu/=K; md/=K; for(int i=0;i<K;i++){double d=X[i]-mu;m2+=d*d;m3+=d*d*d;m4+=d*d*d*d;cv+=d*(D[i]-md);} m2/=K;m3/=K;m4/=K;cv/=K; double e=exp(1.0);
 // The standard errors treat the samples as independent; successive states of the chain jm are correlated.
 printf("%-3s n=%3d rows=%3d samples=%6d mean=%.3f +- %.3f (predicted %.3f)  var/mean=%.3f +- %.3f (1-e/n=%.3f)  skewness=%.2f +- %.2f  excess kurtosis=%.2f +- %.2f  cov(X,S^2/rows)=%.2f\n",v[1],n,m,K,mu,sqrt(m2/K),e*m*(m-1)/2/n,m2/mu,m2/mu*sqrt(2.0/K),1-e/n,m3/pow(m2,1.5),sqrt(6.0/K),m4/m2/m2-3,sqrt(24.0/K),cv); }
