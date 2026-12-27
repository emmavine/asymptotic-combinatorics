// Exact mean and variance of X, the number of pairs of rows whose quotient is a single n-cycle, over all Latin squares
// of order n = 3, ..., 6 with first row 1, 2, ..., n (permuting the columns does not change X).
#include <cstdio>
#include <vector>
using namespace std;
int n, L[8][8], colmask[8]; long long cnt, s1, s2; long long hist[64];
bool ham(int a, int b){ int inv[8]; for(int c=0;c<n;c++) inv[L[b][c]]=c; int x=0,k=0; do{ x=inv[L[a][x]]; k++; }while(x); return k==n; }
void go(int r, int c, int used, int X){
  if(r==n){ cnt++; s1+=X; s2+=X*X; hist[X]++; return; }
  if(c==n){ int Y=X; for(int b=0;b<r;b++) Y+=ham(r,b); go(r+1,0,0,Y); return; }
  for(int s=0;s<n;s++) if(!(used>>s&1) && !(colmask[c]>>s&1)){ L[r][c]=s; colmask[c]|=1<<s; go(r,c+1,used|1<<s,X); colmask[c]&=~(1<<s); } }
int main(){ for(n=3;n<=6;n++){ cnt=s1=s2=0; for(int i=0;i<64;i++)hist[i]=0; for(int c=0;c<n;c++){L[0][c]=c;colmask[c]=1<<c;} go(1,0,0,0);
  double m=(double)s1/cnt; printf("n=%d squares/n!=%lld sum X=%lld sum X^2=%lld mean=%.6f variance=%.6f  e(n-1)/2=%.4f\n",n,cnt,s1,s2,m,(double)s2/cnt-m*m,2.718281828459045*(n-1)/2); } }
