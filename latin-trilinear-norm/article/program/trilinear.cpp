// Adversarial search for large values of the centred trilinear form of a Latin square, and of
// sigma_2(sum_{i in X} M_i)/sqrt|X| over sets X of rows of given size.
// Usage: trilinear n squares starts seed [cyclic]
// Squares: Jacobson-Matthews chain, n^3 proper steps from the cyclic square, then n^3/2 between samples.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std; typedef vector<double> V; mt19937_64 rng;
int n; vector<vector<int>> cube; // cube via three partner tables with one possible improper cell
// simple JM on the incidence cube
vector<signed char> c; inline signed char& C(int x,int y,int z){return c[(size_t)(x*n+y)*n+z];}
bool proper=true; int ix,iy,iz;
void step(){ int x,y,z,x2,y2,z2; auto R=[&](int m){return (int)(rng()%m);};
 if(proper){ do{x=R(n);y=R(n);z=R(n);}while(C(x,y,z)); for(x2=0;C(x2,y,z)!=1;x2++); for(y2=0;C(x,y2,z)!=1;y2++); for(z2=0;C(x,y,z2)!=1;z2++);}
 else { x=ix;y=iy;z=iz; int k; k=R(2); for(x2=0;;x2++) if(C(x2,y,z)==1&&k--==0)break; k=R(2); for(y2=0;;y2++) if(C(x,y2,z)==1&&k--==0)break; k=R(2); for(z2=0;;z2++) if(C(x,y,z2)==1&&k--==0)break; }
 C(x,y,z)++;C(x,y2,z2)++;C(x2,y,z2)++;C(x2,y2,z)++;C(x2,y,z)--;C(x,y2,z)--;C(x,y,z2)--;C(x2,y2,z2)--;
 if(C(x2,y2,z2)<0){proper=false;ix=x2;iy=y2;iz=z2;} else proper=true; }
void run(long k){ while(k>0||!proper){ step(); if(proper)k--; } }
vector<int> L; // L[i*n+a]=b
double nrm(V&v){double s=0;for(double t:v)s+=t*t;s=sqrt(s);if(s>0)for(double&t:v)t/=s;return s;}
void cen(V&v){double s=0;for(double t:v)s+=t;s/=n;for(double&t:v)t-=s;}
double alt(V&w,V&p,V&q,int it){ double val=0; // p,q centred: the form is then exactly the centred one
 for(int r=0;r<it;r++){ V a(n,0),b(n,0),d(n,0);
  for(int i=0;i<n;i++){double s=0;for(int x=0;x<n;x++)s+=p[x]*q[L[i*n+x]];a[i]=s;} w=a; nrm(w);
  for(int i=0;i<n;i++)for(int x=0;x<n;x++)b[x]+=w[i]*q[L[i*n+x]]; p=b;cen(p);nrm(p);
  for(int i=0;i<n;i++)for(int x=0;x<n;x++)d[L[i*n+x]]+=w[i]*p[x]; q=d;cen(q);double nv=nrm(q); if(fabs(nv-val)<1e-9){val=nv;break;} val=nv; } return val; }
double setX(vector<int>&X,V&p,V&q,int x,int it){ double val=0; // alternate: X = x rows with largest p M_i q ; p,q = power iteration
 for(int r=0;r<it;r++){ vector<pair<double,int>> s(n); for(int i=0;i<n;i++){double t=0;for(int y=0;y<n;y++)t+=p[y]*q[L[i*n+y]];s[i]={-t,i};}
  partial_sort(s.begin(),s.begin()+x,s.end()); X.resize(x); for(int k=0;k<x;k++)X[k]=s[k].second; double old=val;
  for(int h=0;h<4;h++){ V b(n,0),d(n,0); for(int i:X)for(int y=0;y<n;y++)b[y]+=q[L[i*n+y]]; p=b;cen(p);nrm(p); for(int i:X)for(int y=0;y<n;y++)d[L[i*n+y]]+=p[y]; q=d;cen(q);val=nrm(q);} 
  if(fabs(val-old)<1e-7)break; } return val; }
int main(int ac,char**av){ n=atoi(av[1]);int S=atoi(av[2]),st=atoi(av[3]);rng.seed(atoi(av[4]));bool cyc=ac>5; c.assign((size_t)n*n*n,0);
 for(int i=0;i<n;i++)for(int a=0;a<n;a++)C(i,a,(i+a)%n)=1; normal_distribution<double>g; long N3=(long)n*n*n;
 double mx=0,sm=0; vector<int> xs; for(int x=2;x<=n/2;x*=2)xs.push_back(x); vector<double> bx(xs.size(),0);
 for(int s=0;s<S;s++){ if(!cyc)run(s?N3/2:N3); L.assign(n*n,0); for(int i=0;i<n;i++)for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(C(i,a,b)==1)L[i*n+a]=b;
  double best=0; for(int k=0;k<st;k++){ V w(n),p(n),q(n); int m=(k%4==0)?n:(k%4==1?3:(k%4==2?8:max(2,(int)sqrt(n))));
    for(int j=0;j<m;j++){p[rng()%n]+=m==n?g(rng):1;q[rng()%n]+=m==n?g(rng):1;} cen(p);cen(q);nrm(p);nrm(q); if(p[0]!=p[0]||q[0]!=q[0])continue;
    double v=alt(w,p,q,300); if(v==v)best=max(best,v);
    size_t t=k%xs.size(); vector<int>X; for(auto&z:p)z=g(rng);for(auto&z:q)z=g(rng);cen(p);cen(q);nrm(p);nrm(q); double u=setX(X,p,q,xs[t],60)/sqrt(xs[t]); if(u==u)bx[t]=max(bx[t],u);} 
  mx=max(mx,best); sm+=best; }
 printf("n=%d %s squares=%d starts=%d  trilinear: max %.3f mean %.3f | sigma2(X)/sqrt x:",n,cyc?"cyclic":"random",S,st,mx,sm/S); for(size_t t=0;t<xs.size();t++)printf(" x=%d:%.2f",xs[t],bx[t]); puts(""); }
