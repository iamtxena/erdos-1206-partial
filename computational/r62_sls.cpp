// R62 (Claude): independent checker + simulated annealing for t(h)=min sum(|M_v|-1)
// over nonempty 4-bit omission masks with every cube-sum collision row ORing to 15.
// Rows are recomputed here from scratch (no reuse of B55/B59/B61 code).
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <cctype>
#include <cmath>
#include <string>
#include <vector>
#include <array>
#include <map>
#include <set>
#include <random>
#include <algorithm>
using namespace std; typedef unsigned long long u64; typedef __int128 i128;
int h; vector<array<int,4>> rows; vector<vector<int>> inc;
void build(int H){ h=H; map<u64,vector<pair<int,int>>> m;
  for(int a=1;a<=h;a++)for(int b=a;b<=h;b++) m[(u64)a*a*a+(u64)b*b*b].push_back({a,b});
  rows.clear(); inc.assign(h+1,{});
  for(auto&[s,v]:m) for(size_t i=0;i<v.size();i++)for(size_t j=i+1;j<v.size();j++){
    array<int,4> r={v[i].first,v[i].second,v[j].first,v[j].second};
    set<int> S(r.begin(),r.end()); assert(S.size()==4); rows.push_back(r);}
  for(int k=0;k<(int)rows.size();k++) for(int x:rows[k]) inc[x].push_back(k);}
int hexv(char c){return isdigit(c)?c-'0':c-'a'+10;}
int main(int argc,char**argv){ string mode=argv[1];
 if(mode=="check"){ // check H hexstring : prints t, J, and Sidon check of every list
  build(atoi(argv[2])); string s=argv[3]; assert((int)s.size()==h);
  vector<int> M(h+1); int t=0; for(int v=1;v<=h;v++){M[v]=hexv(s[v-1]); assert(M[v]>=1&&M[v]<=15); t+=__builtin_popcount(M[v])-1;}
  for(auto&r:rows){int o=0;for(int x:r)o|=M[x]; if(o!=15){printf("ROW FAIL %d %d %d %d\n",r[0],r[1],r[2],r[3]);return 1;}}
  int J=0; for(int c=0;c<4;c++){ vector<int> A; for(int v=1;v<=h;v++) if(!(M[v]>>c&1)) A.push_back(v);
    J+=A.size(); set<u64> S; for(size_t i=0;i<A.size();i++)for(size_t j=i;j<A.size();j++){u64 x=(u64)A[i]*A[i]*A[i]+(u64)A[j]*A[j]*A[j]; if(!S.insert(x).second){puts("SIDON FAIL");return 1;}}}
  printf("h=%d rows=%zu t=%d J=%d (3h-t=%d) ok\n",h,rows.size(),t,J,3*h-t); return 0;}
 // sls H budget seed iters [initial hex]
 build(atoi(argv[2])); int B=atoi(argv[3]); mt19937_64 rng(atoll(argv[4])); long long iters=atoll(argv[5]);
 vector<int> M(h+1,1); if(argc>6){string s=argv[6]; for(int v=1;v<=(int)s.size()&&v<=h;v++)M[v]=hexv(s[v-1]);}
 for(int v=1;v<=h;v++) if(!M[v]) M[v]=1<<(rng()%4);
 vector<int> deg(h+1); for(int v=1;v<=h;v++)deg[v]=inc[v].size();
 // isolated sites: mask 1, cost 0
 auto rowor=[&](int k){int o=0;for(int x:rows[k])o|=M[x];return o;};
 auto viol=[&](){int s=0;for(size_t k=0;k<rows.size();k++)s+=4-__builtin_popcount(rowor(k));return s;};
 auto cost=[&](){int t=0;for(int v=1;v<=h;v++)t+=__builtin_popcount(M[v])-1;return t;};
 // objective: violations*W + max(0,cost-B)*W2 ; seek viol=0 & cost<=B
 int V=viol(), C=cost(); double T=1.0; int best=1e9; vector<int> active; for(int v=1;v<=h;v++) if(deg[v])active.push_back(v);
 for(long long it=0;it<iters;it++){
  int v=active[rng()%active.size()]; int nm=1+rng()%15; if(nm==M[v])continue;
  int dV=0; for(int k:inc[v]){int o=0;for(int x:rows[k]) if(x!=v)o|=M[x]; dV+=__builtin_popcount(o|M[v])-__builtin_popcount(o|nm);}
  int dC=__builtin_popcount(nm)-__builtin_popcount(M[v]);
  auto obj=[&](int V,int C){return 1.0*V+1.0*max(0,C-B);};
  double d=obj(V+dV,C+dC)-obj(V,C);
  if(d<=0||exp(-d/T)>(rng()%1000000)/1e6){M[v]=nm;V+=dV;C+=dC;}
  T=0.25+0.35*((it%2000000)<200000);
  if(V==0&&C<=B){ string s; for(int u=1;u<=h;u++) s+="0123456789abcdef"[M[u]]; printf("FOUND h=%d t=%d %s\n",h,C,s.c_str()); return 0;}
  int sc=V*100+max(0,C-B); if(sc<best){best=sc;}
 }
 printf("NOTFOUND h=%d B=%d bestscore=%d\n",h,B,best); return 2;}
