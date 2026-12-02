```python
# Try to recover the permutation action without table files. Use the
# Y-diagram presentations with the spider relator, and enumerate cosets
# along the inclusions of diagrams. An index alone is NOT identification.
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Row=array<int,16>;
struct TC {
 int n, cap, first=1, live=0, peak=0;
 vector<Row> t; vector<int> p; vector<vector<int>> rel;
 TC(int n_,int c):n(n_),cap(c),t(1),p(1) { add(); }
 int add(){if(int(p.size())>cap) throw 1; int i=p.size();p.push_back(i);t.emplace_back(Row{});++live;peak=max(peak,live);return i;}
 int root(int i){while(i!=p[i]){p[i]=p[p[i]];i=p[i];}return i;}
 void merge(int a,int b){
  vector<pair<int,int>> q{{a,b}};
  while(!q.empty()){
   auto [u,v]=q.back();q.pop_back();u=root(u);v=root(v);
   if(u==v)continue;if(u>v)swap(u,v);p[v]=u;--live;
   for(int s=0;s<n;s++)if(t[v][s]){
    int w=root(t[v][s]);
    if(t[u][s])q.push_back({w,t[u][s]});else t[u][s]=w;
   }
  }
 }
 void link(int a,int s,int b){
  a=root(a);b=root(b);int w=t[a][s],v=t[b][s];
  t[a][s]=b;t[b][s]=a;if(w)merge(w,b);if(v)merge(v,a);
 }
 void scan(int a,const vector<int>& r){
  int i=0,j=int(r.size())-1,b=root(a);a=b;
  while(i<=j && t[a][r[i]])a=root(t[a][r[i++]]);
  while(i<=j && t[b][r[j]])b=root(t[b][r[j--]]);
  if(i>j){merge(a,b);return;}
  while(i<j){int w=add();link(a,r[i++],w);a=root(w);}
  link(a,r[i],b);
 }
 int run(){
  for(int i=1;i<int(p.size());i++)if(root(i)==i){
   for(auto &r:rel){scan(i,r);if(root(i)!=i)break;}
  }
  for(int i=1;i<int(p.size());i++)if(root(i)==i)
   for(int s=0;s<n;s++)if(!t[i][s])throw 2;
  return live;
 }
};
int main(int argc,char**argv){
 vector<int> len;for(int k=1;k<=3;k++)len.push_back(atoi(argv[k]));
 int arm=atoi(argv[4]),cap=atoi(argv[5]);int n=1+len[0]+len[1]+len[2];
 TC g(n,cap);int last=0,missing=-1;vector<int> spider;
 vector<vector<bool>> adj(n,vector<bool>(n));
 for(int a=0;a<3;a++){
  spider.insert(spider.end(),{0,last+1,last+2});
  int prev=0;for(int j=0;j<len[a];j++){++last;adj[prev][last]=adj[last][prev]=true;prev=last;}
  if(a==arm)missing=last;
 }
 for(int i=0;i<n;i++)if(i!=missing)g.link(1,i,1);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  vector<int> r;for(int k=0;k<(adj[i][j]?3:2);k++)r.insert(r.end(),{i,j});
  g.rel.push_back(r);
 }
 vector<int> r;for(int i=0;i<10;i++)r.insert(r.end(),spider.begin(),spider.end());g.rel.push_back(r);
 try{
  int d=g.run();cout<<"index "<<d<<" created "<<g.p.size()-1;
  vector<int> id(g.p.size());int u=0;
  for(int i=1;i<int(id.size());i++)if(g.root(i)==i)id[i]=++u;
  vector<Row> finish(d+1);
  for(int i=1;i<int(id.size());i++)if(id[i])for(int j=0;j<n;j++)
   finish[id[i]][j]=id[g.root(g.t[i][j])];
  for(int i=1;i<=d;i++)for(auto &rel:g.rel){int k=i;for(int j:rel)k=finish[k][j];if(k!=i)throw 3;}
  vector<char> seen(d+1);vector<int> orb;
  for(int i=1;i<=d;i++)if(!seen[i]){
   vector<int> q{i};seen[i]=1;for(int k=0;k<int(q.size());k++)for(int j=0;j<n;j++)if(j!=missing){
    int b=finish[q[k]][j];if(!seen[b]){q.push_back(b);seen[b]=1;}
   }orb.push_back(q.size());
  }
  sort(orb.begin(),orb.end());cout<<" subdegrees";for(int b:orb)cout<<" "<<b;
 }catch(int e){cout<<" stop "<<e<<" live "<<g.live<<" peak "<<g.peak;}
 cout<<"\n";
}
"""
cc = shutil.which("c++") or shutil.which("g++")
if cc:
    with tempfile.TemporaryDirectory() as td:
        cpp, exe = Path(td)/"enumerate.cpp", Path(td)/"enumerate"
        cpp.write_text(src)
        subprocess.run([cc,"-std=c++17","-O3",str(cpp),"-o",str(exe)],check=True)
        for lens in [(3,2,2),(3,3,2),(4,2,2),(4,3,2),(3,3,3),(4,4,2),(4,3,3)]:
            for j in sorted({lens.index(v) for v in lens if v>2}):
                try:
                    r=subprocess.run([str(exe),*map(str,lens),str(j),"1500000"],
                                     capture_output=True,text=True,timeout=12,check=True)
                    print(lens,"remove tip",j,r.stdout.strip(),flush=True)
                except subprocess.TimeoutExpired:
                    print(lens,"remove tip",j,"timeout",flush=True)
else:
    print("No C++ compiler for coset enumeration")
```
