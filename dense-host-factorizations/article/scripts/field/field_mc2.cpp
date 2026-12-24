// Monte-Carlo check of FieldNear at y = 1: E_sigma prod_cells sum_{T in cell} haf(k R_T), R = A/g - J/N.
// usage: field_mc graphfile k samples seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <numeric>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int N,g; if(fscanf(f,"%d %d",&N,&g)!=2) return 1;
  int k=atoi(argv[2]), S=atoi(argv[3]); std::mt19937_64 rng(atoi(argv[4]));
  std::vector<double> W(N*N,-(double)k/N); int u,v;
  while(fscanf(f,"%d %d",&u,&v)==2){W[u*N+v]+=(double)k/g; W[v*N+u]+=(double)k/g;}
  std::vector<double> dp; std::vector<int> perm(k);
  double s=0,s2=0;
  for(int it=0;it<S;it++){
    std::vector<std::vector<int>> cell(k*k);
    for(int x=0;x<N;x++){std::iota(perm.begin(),perm.end(),0); std::shuffle(perm.begin(),perm.end(),rng);
      for(int i=0;i<k;i++) cell[i*k+perm[i]].push_back(x);}
    double prod=1;
    for(auto&c:cell){ int m=c.size(); if(m>28){fprintf(stderr,"skipped large cell\n");prod=0;break;}
      dp.assign((size_t)1<<m,0); dp[0]=1;
      for(unsigned M=1;M<(1u<<m);M++){ int i=__builtin_ctz(M); unsigned r=M&(M-1); double a=dp[r];
        for(unsigned t=r;t;t&=t-1){int j=__builtin_ctz(t); a+=W[c[i]*N+c[j]]*dp[r&~(1u<<j)];} dp[M]=a; }
      prod*=dp[((size_t)1<<m)-1]; }
    s+=prod; s2+=prod*prod;
  }
  double mean=s/S, se=sqrt((s2/S-mean*mean)/S), p=(double)g/N, pred=exp(k/(2*p));
  printf("N=%d g=%d k=%d samples=%d  ratio %.4f +- %.4f\n",N,g,k,S,mean/pred,se/pred);
}
