// Exact law of the number X of intercalates (2x2 subsquares) of a uniform Latin square.
// n <= 5: all squares. n = 6, 7: reduced squares (X is invariant under permutations of rows,
// columns and symbols, and every reduced square has the same number n!(n-1)! of images).
// usage: exact n mode   mode 0 = all squares, 1 = reduced
#include <bits/stdc++.h>
using namespace std;
int n,mode; int L[8][8]; unsigned colm[8],rowm[8]; map<int,long long> H; long long cnt=0;
int X(){int x=0;for(int r=0;r<n;r++)for(int s=r+1;s<n;s++)for(int c=0;c<n;c++)for(int d=c+1;d<n;d++)
  if(L[r][c]==L[s][d]&&L[r][d]==L[s][c])x++;return x;}
void rec(int r,int c){ if(r==n){H[X()]++;cnt++;return;} if(c==n){rec(r+1,0);return;}
  if(mode&&(r==0||c==0)){int v=r+c;if((colm[c]|rowm[r])>>v&1)return;L[r][c]=v;colm[c]|=1u<<v;rowm[r]|=1u<<v;rec(r,c+1);colm[c]&=~(1u<<v);rowm[r]&=~(1u<<v);return;}
  unsigned f=~(colm[c]|rowm[r])&((1u<<n)-1);
  if(mode){} // reduced squares: the first column constraint is checked when it is reached
  while(f){int v=__builtin_ctz(f);f&=f-1;L[r][c]=v;colm[c]|=1u<<v;rowm[r]|=1u<<v;rec(r,c+1);colm[c]&=~(1u<<v);rowm[r]&=~(1u<<v);}}
int main(int a,char**b){n=atoi(b[1]);mode=atoi(b[2]);rec(0,0);
  __int128 s1=0,s2=0;for(auto&p:H){s1+=(__int128)p.first*p.second;s2+=(__int128)p.first*p.first*p.second;}
  long long g=__gcd((long long)s1,cnt);double m=(double)s1/cnt,v=(double)s2/cnt-m*m,t3=0;for(auto&p:H)t3+=pow(p.first-m,3)*p.second/cnt;
  printf("n=%d mode=%d squares=%lld  E X = %lld/%lld = %.6f  n(n-1)/4 = %.4f  Var X = %.6f  Var X/(n^2/4) = %.4f  skewness = %.3f\n",n,mode,cnt,(long long)s1/g,cnt/g,m,n*(n-1)/4.0,v,v/(n*n/4.0),t3/pow(v,1.5));
  for(auto&p:H)printf(" %d:%lld",p.first,p.second);puts("");}
