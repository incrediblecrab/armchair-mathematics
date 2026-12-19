```python
from pathlib import Path
import subprocess
Path("cores.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using E=pair<int,int>; using V=vector<int>; using G=vector<E>;
using P=vector<V>;
struct Canon {
 int n; int a[12][12]={}; string best; G graph;
 void dfs(P p){
  while(true){
   P q;
   for(auto &cell:p){
    if(cell.size()==1){q.push_back(cell);continue;}
    map<unsigned,V> groups;
    for(int v:cell){
     unsigned s=0; for(auto &d:p){int z=0;for(int w:d)z+=a[v][w]; s=4*s+z;}
     groups[s].push_back(v);
    }
    for(auto &g:groups)q.push_back(g.second);
   }
   if(q.size()==p.size())break;
   p=move(q);
  }
  int j=-1; for(int i=0;i<(int)p.size();i++)if(p[i].size()>1 && (j<0||p[i].size()<p[j].size()))j=i;
  if(j<0){
   string s; for(int i=0;i<n;i++)for(int k=i;k<n;k++)s+=char(a[p[i][0]][p[k][0]]);
   if(best.empty()||s<best)best=move(s);
   return;
  }
  for(int v:p[j]){
   P q=p; q[j].erase(find(q[j].begin(),q[j].end(),v)); q.insert(q.begin()+j,V{v});dfs(move(q));
  }
 }
 Canon(int n,const G &g):n(n){
  for(auto [u,v]:g){a[u][v]++; if(u!=v)a[v][u]++;}
  V vs(n); iota(vs.begin(),vs.end(),0);dfs(P{vs});
  int t=0;for(int i=0;i<n;i++)for(int j=i;j<n;j++,t++)for(int k=0;k<best[t];k++)graph.emplace_back(i,j);
 }
};
int main(){
 vector<G> prev{G{{0,1},{0,1},{0,1}},G{{0,0},{0,1},{1,1}}};
 FILE *f=fopen("cores.dat","w");
 for(int n=2;n<=12;n+=2){
  int usable=0;
  for(auto g:prev){
   sort(g.begin(),g.end());int need=0;for(int i=0;i<(int)g.size();i++){
    if(g[i].first==g[i].second)need+=2;
    else if(i && g[i]==g[i-1])need++;
   }
   if(need<=5){usable++;fprintf(f,"%d",n);for(auto [u,v]:g)fprintf(f," %d %d",u,v);fprintf(f,"\n");}
  }
  printf("%d %zu usable %d\n",n,prev.size(),usable);fflush(stdout);
  if(n==12)break;
  map<string,G> next;
  for(auto &g:prev){
   int m=g.size();
   for(int i=0;i<m;i++){
    if(i && g[i]==g[i-1])continue;
    int a=g[i].first,b=g[i].second;
    for(int j=i-1;j<m;j++){
     if(j>i+1 && g[j]==g[j-1])continue;
     G h;for(int k=0;k<m;k++)if(k!=i && (j<=i || k!=j))h.push_back(g[k]);
     if(j<i)h.insert(h.end(),{{a,n},{b,n},{n,n+1},{n+1,n+1}});
     else if(j==i)h.insert(h.end(),{{a,n},{b,n+1},{n,n+1},{n,n+1}});
     else h.insert(h.end(),{{a,n},{b,n},{g[j].first,n+1},{g[j].second,n+1},{n,n+1}});
     Canon c(n+2,h);next.emplace(move(c.best),move(c.graph));
    }
   }
  }
  prev.clear();for(auto &entry:next)prev.push_back(move(entry.second));
 }
 fclose(f);
}
''')
subprocess.run(["g++","-O3","-std=c++17","cores.cpp","-o","cores"],check=True)
subprocess.run(["./cores"],check=True)
```
