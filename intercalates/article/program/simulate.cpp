// Jacobson-Matthews chain on Latin squares of order n; statistics of X = number of intercalates.
// usage: simulate n samples visits_per_sample burn seed ; batch means (50 batches) give the errors.
// Time is counted in visits to PROPER squares: the chain watched on proper squares has the uniform stationary law
// (stopping at the first proper square after a fixed number of steps would give a biased sample).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
static u64 st[2]; static inline u64 rnd(){u64 a=st[0],b=st[1];st[0]=b;a^=a<<23;st[1]=a^b^(a>>17)^(b>>26);return st[1]+b;}
static inline int ri(int n){return (int)((unsigned __int128)rnd()*n>>64);}
int n; const int M=48;
struct Li{signed char k,v[3];inline void add(int x){v[k++]=x;}inline void del(int x){int i=0;while(v[i]!=x)i++;v[i]=v[--k];}};
static Li RC[M][M],RS[M][M],CS[M][M]; static signed char A[M][M][M]; bool imp=false;int ir,ic,is;
static inline void inc(int r,int c,int s){ if(A[r][c][s]==-1){A[r][c][s]=0;return;} A[r][c][s]=1;RC[r][c].add(s);RS[r][s].add(c);CS[c][s].add(r);}
static inline void dec(int r,int c,int s){ if(A[r][c][s]==1){A[r][c][s]=0;RC[r][c].del(s);RS[r][s].del(c);CS[c][s].del(r);}else A[r][c][s]=-1;}
static void step(){int r,c,s,r2,c2,s2;
  if(!imp){do{r=ri(n);c=ri(n);s=ri(n);}while(A[r][c][s]);s2=RC[r][c].v[0];c2=RS[r][s].v[0];r2=CS[c][s].v[0];}
  else{r=ir;c=ic;s=is;s2=RC[r][c].v[rnd()>>63];c2=RS[r][s].v[rnd()>>63];r2=CS[c][s].v[rnd()>>63];}
  inc(r,c,s);dec(r,c,s2);dec(r,c2,s);dec(r2,c,s);inc(r,c2,s2);inc(r2,c,s2);inc(r2,c2,s);dec(r2,c2,s2);
  imp=A[r2][c2][s2]==-1;ir=r2;ic=c2;is=s2;}
int main(int a,char**b){n=atoi(b[1]);long R=atol(b[2]),S=atol(b[3]),B=atol(b[4]);st[0]=atoll(b[5])*0x9E3779B97F4A7C15ULL+1;st[1]=0xD1B54A32D192ED03ULL^st[0]<<7;for(int i=0;i<50;i++)rnd();
  for(int r=0;r<n;r++)for(int c=0;c<n;c++)inc(r,c,(r+c)%n);
  for(long i=0;i<B;i++){step();while(imp)step();}
  vector<double>x(R);double mx2=0;
  for(long k=0;k<R;k++){for(long i=0;i<S;i++){step();while(imp)step();}long X=0;
    for(int r=0;r<n;r++)for(int q=r+1;q<n;q++)for(int c=0;c<n;c++){int d=RS[q][RC[r][c].v[0]].v[0];if(d>c&&RC[r][d].v[0]==RC[q][c].v[0])X++;}
    x[k]=X;}
  double m=0;for(double y:x)m+=y;m/=R;double v=0,s3=0,s4=0;for(double y:x){double d=y-m;v+=d*d;s3+=d*d*d;s4+=d*d*d*d;}v/=R;s3/=R*pow(v,1.5);s4=s4/(R*v*v)-3;
  int nb=50;double e1=0,e2=0;for(int j=0;j<nb;j++){double q=0,w=0;long l=R/nb;for(long k=j*l;k<(j+1)*l;k++){q+=x[k]-m;w+=(x[k]-m)*(x[k]-m);}q/=l;w=w/l-v;e1+=q*q;e2+=w*w;}
  e1=sqrt(e1/nb/(nb-1));e2=sqrt(e2/nb/(nb-1));
  double c1=0;for(long k=0;k+1<R;k++)c1+=(x[k]-m)*(x[k+1]-m);c1/=R*v;
  // Kolmogorov distance to the normal law with mean n(n-1)/4 and variance n^2/4, with continuity correction
  vector<double>y=x;sort(y.begin(),y.end());double D=0;for(long k=0;k<R;){long l=k;while(l<R&&y[l]==y[k])l++;double z=(y[k]+0.5-n*(n-1)/4.0)/(n/2.0);D=max(D,fabs((double)l/R-0.5*erfc(-z/sqrt(2))));k=l;}
  printf("n=%2d samples=%ld seed=%s  mean - n(n-1)/4 = %+.3f +- %.3f   variance/(n^2/4) = %.3f +- %.3f   skewness %+.2f   excess kurtosis %+.2f   Kolmogorov distance %.4f   lag-one autocorrelation %+.3f\n",n,R,b[5],m-n*(n-1)/4.0,e1,v/(n*n/4.0),e2/(n*n/4.0),s3,s4,D,c1);}
