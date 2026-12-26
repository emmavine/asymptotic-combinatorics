// Exact number of resolutions (partitions of the lines into parallel classes) of small line systems.
// kind 2: PG(2d-1,2); kind 3: AG(d,3). Method: list all parallel classes, exact cover of the lines by classes.
// Usage: resolutions_small kind d [seconds]. Deterministic. Memory: a few MB.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <bitset>
#include <ctime>
using namespace std; typedef unsigned long long u64; typedef bitset<128> B;
int N; vector<vector<int>> th, id; vector<vector<int>> L; vector<B> cls; vector<vector<int>> by; u64 cnt=0,nodes=0; double lim=55; clock_t t0; bool stop=false;
void spreads(vector<char>&u,B cur,int left){ if(!left){cls.push_back(cur);return;} int x=0; while(u[x])x++; u[x]=1; for(int y=x+1;y<N;y++) if(!u[y]){int z=th[x][y]; if(z>y&&!u[z]){u[y]=u[z]=1; B c=cur; c.set(id[x][y]); spreads(u,c,left-1); u[y]=u[z]=0;}} u[x]=0;}
void cover(B used,int left,const vector<int>&cand){ if(stop) return; if((++nodes&0xfff)==0&&double(clock()-t0)/CLOCKS_PER_SEC>lim){stop=true;return;} if(!left){cnt++;return;}
 // line with the fewest candidate classes
 static thread_local int c[128]; for(size_t e=0;e<L.size();e++)c[e]=0; for(int k:cand) for(size_t e=cls[k]._Find_first();e<128;e=cls[k]._Find_next(e))c[e]++;
 int b=-1; for(size_t e=0;e<L.size();e++) if(!used[e]&&(b<0||c[e]<c[b]))b=e; if(c[b]==0)return;
 for(int k:cand) if(cls[k][b]){ vector<int> nc; for(int j:cand) if((cls[j]&cls[k]).none()) nc.push_back(j); cover(used|cls[k],left-1,nc);} }
int main(int a,char**v){ int kind=atoi(v[1]),d=atoi(v[2]); if(a>3)lim=atof(v[3]); t0=clock(); if(kind==2){N=(1<<(2*d))-1; th.assign(N,vector<int>(N,-1)); for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(x!=y)th[x][y]=((x+1)^(y+1))-1;} else {N=1;for(int i=0;i<d;i++)N*=3; th.assign(N,vector<int>(N,-1)); for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(x!=y){int z=0,p=1,s=x,t=y; for(int i=0;i<d;i++){int q=(6-s%3-t%3)%3; z+=q*p;p*=3;s/=3;t/=3;} th[x][y]=z;}}
 id.assign(N,vector<int>(N,-1)); for(int x=0;x<N;x++)for(int y=x+1;y<N;y++){int z=th[x][y]; if(z>y){int k=L.size(); L.push_back({x,y,z}); id[x][y]=id[y][x]=id[x][z]=id[z][x]=id[y][z]=id[z][y]=k;}}
 vector<char>u(N,0); spreads(u,B(),N/3); printf("%s N=%d lines=%zu classes per resolution=%d parallel classes=%zu\n",kind==2?"PG(2d-1,2)":"AG(d,3)",N,L.size(),(N-1)/2,cls.size()); fflush(stdout);
 vector<int> all; for(size_t k=0;k<cls.size();k++)all.push_back(k); cover(B(),(N-1)/2,all); printf("resolutions%s=%llu nodes=%llu time=%.1f\n",stop?" (INCOMPLETE, partial count)":"",cnt,nodes,double(clock()-t0)/CLOCKS_PER_SEC); }
