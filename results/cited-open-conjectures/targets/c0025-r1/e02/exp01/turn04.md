```python
from pathlib import Path
from tempfile import mkdtemp
import shutil
import subprocess
import time

# Felsch enumeration: propagate deductions around both sides of each new
# edge before defining another coset. Save any resulting action for turn 5.
work = Path(mkdtemp(prefix="fischer-action-", dir=".")).resolve()
print("work:", work, flush=True)
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Row=array<int,12>;
struct Edge{int a,s,b;};
struct TC {
 int n, cap, live=1, merged=0;
 vector<Row> t{Row{},Row{}}; vector<int> p{0,1};
 vector<Edge> todo; vector<pair<int,int>> eqs; vector<vector<int>> sp;
 TC(int n_,int cap_):n(n_),cap(cap_){}
 int root(int a){while(a!=p[a]){p[a]=p[p[a]];a=p[a];}return a;}
 int get(int a,int s){return root(t[a][s]);}
 void link(int a,int s,int b){
  a=root(a);b=root(b);int x=get(a,s),y=get(b,s);
  if(x==b && y==a)return;
  if(x && x!=b)eqs.emplace_back(x,b);
  if(y && y!=a)eqs.emplace_back(y,a);
  t[a][s]=b;t[b][s]=a;todo.push_back({a,s,b});
 }
 void merges(){
  while(!eqs.empty()){
   auto [u,v]=eqs.back();eqs.pop_back();u=root(u);v=root(v);
   if(u==v)continue;if(u>v)swap(u,v);p[v]=u;--live;++merged;
   for(int s=0;s<n;s++)if(t[v][s]){
    int b=get(v,s),a=get(u,s);
    if(a){if(a!=b)eqs.emplace_back(a,b);}
    else {t[u][s]=b;t[b][s]=u;todo.push_back({u,s,b});}
   }
  }
 }
 bool adj[12][12]{};
 void polygon(int a,int s,int b,int j){
  int len=adj[s][j]?5:3, l=0,r=len-1;
  for(;l<=r;l++){int x=get(a,(l&1)?s:j);if(!x)break;a=x;}
  if(l>r){if(a!=b)eqs.emplace_back(a,b);return;}
  for(;l<r;r--){int x=get(b,(r&1)?s:j);if(!x)return;b=x;}
  link(a,(l&1)?s:j,b);
 }
 void spider(int a,int s,int b,const vector<int>&w,int pos){
  // The known edge runs from b to a. Scan the remaining 89 letters.
  int l=1,r=89,lp=(pos+1)%9,rp=(pos+8)%9;
  for(;l<=r;l++){int x=get(a,w[lp]);if(!x)break;a=x;if(++lp==9)lp=0;}
  if(l>r){if(a!=b)eqs.emplace_back(a,b);return;}
  for(;l<r;r--){int x=get(b,w[rp]);if(!x)return;b=x;if(--rp<0)rp=8;}
  link(a,w[lp],b);
 }
 void drain(){
  while(!todo.empty() || !eqs.empty()){
   merges();if(todo.empty())break;
   auto [a,s,b]=todo.back();todo.pop_back();a=root(a);b=root(b);
   for(int j=0;j<n;j++)if(j!=s)polygon(a,s,b,j);
   auto &w=sp[0];
   for(int i=0;i<9;i++)if(w[i]==s){spider(a,s,b,w,i);if(a!=b)spider(b,s,a,w,i);}
  }
 }
 vector<Row> enumerate(vector<int> lens,int omit){
  vector<int>w;int last=0;
  for(int z:lens){w.insert(w.end(),{0,last+1,last+2});int prev=0;
   while(z--){++last;adj[prev][last]=adj[last][prev]=true;prev=last;}}
  sp.push_back(w);
  for(int j=0;j<n;j++)if(j!=omit)link(1,j,1);
  drain();
  for(int a=1;a<int(t.size());a++)if(root(a)==a){
   for(int j=0;j<n && root(a)==a;j++)if(!get(a,j)){
    if(live>=cap || t.size()>5000000)throw 1;
    int b=t.size();t.push_back(Row{});p.push_back(b);++live;link(a,j,b);drain();
   }
   if((a&131071)==0)cerr<<"progress "<<a<<" "<<live<<"\n";
  }
  vector<int> ids(t.size());int u=0;
  for(int i=1;i<int(t.size());i++)if(root(i)==i)ids[i]=++u;
  vector<Row> f(u);
  for(int i=1;i<int(t.size());i++)if(ids[i])for(int j=0;j<n;j++){
   int b=get(i,j);if(!b)throw 2;f[ids[i]-1][j]=ids[b]-1;}
  for(int i=0;i<u;i++){
   for(int j=0;j<n;j++){
    if(f[f[i][j]][j]!=i)throw 3;
    for(int k=0;k<j;k++){int b=i;
     for(int m=0;m<(adj[j][k]?3:2);m++)b=f[f[b][j]][k];
     if(b!=i)throw 4;}}
   int b=i;for(int m=0;m<10;m++)for(int j:w)b=f[b][j];if(b!=i)throw 5;
  }
  return f;
 }
};
vector<vector<int>> suborbs(const vector<Row>&f,int n,int omit){
 vector<char> seen(f.size());vector<vector<int>> orbs;
 for(int i=0;i<int(f.size());i++)if(!seen[i]){
  vector<int> q{i};seen[i]=1;
  for(int k=0;k<int(q.size());k++)for(int j=0;j<n;j++)if(j!=omit){
   int b=f[q[k]][j];if(!seen[b]){seen[b]=1;q.push_back(b);}}
  orbs.push_back(move(q));
 }
 return orbs;
}
vector<Row> quotient(const vector<Row>&f,int n,int b){
 int d=f.size();vector<int> p(d),sz(d,1);iota(p.begin(),p.end(),0);
 auto root=[&](int a){while(a!=p[a]){p[a]=p[p[a]];a=p[a];}return a;};
 vector<pair<int,int>> q{{0,b}};
 for(size_t k=0;k<q.size();k++){
  auto [a,b]=q[k];int u=root(a),v=root(b);if(u==v)continue;
  if(sz[u]<sz[v])swap(u,v);p[v]=u;sz[u]+=sz[v];if(sz[u]>d/306936)return {};
  for(int j=0;j<n;j++)q.emplace_back(f[a][j],f[b][j]);
 }
 vector<int> id(d,-1);int h=0;
 for(int i=0;i<d;i++){int u=root(i);if(id[u]<0)id[u]=h++;}
 if(h!=306936)return {};vector<Row> out(h);
 for(int i=0;i<d;i++)for(int j=0;j<n;j++)out[id[root(i)]][j]=id[root(f[i][j])];
 return out;
}
int main(int argc,char**argv){
 vector<int> lens{atoi(argv[1]),atoi(argv[2]),atoi(argv[3])};
 int n=1+accumulate(lens.begin(),lens.end(),0),arm=atoi(argv[4]);
 int omit=accumulate(lens.begin(),lens.begin()+arm+1,0);TC tc(n,atoi(argv[5]));
 try{
  auto f=tc.enumerate(lens,omit);
  auto os=suborbs(f,n,omit);
  cout<<"index "<<f.size()<<" subdegrees";for(auto &o:os)cout<<" "<<o.size();cout<<endl;
  if(f.size()>306936 && f.size()%306936==0){
   for(auto&o:os)if(o[0] && o.size()<f.size()/306936){
    auto h=quotient(f,n,o[0]);if(!h.empty()){f=move(h);break;}}
  }
  os=suborbs(f,n,omit);vector<int> sizes;for(auto&o:os)sizes.push_back(o.size());
  sort(sizes.begin(),sizes.end());
  cout<<"final subdegrees";for(int s:sizes)cout<<" "<<s;cout<<endl;
  if(sizes!=vector<int>{1,3510,28160} && sizes!=vector<int>{1,31671,275264})return 0;
  ofstream out(argv[6],ios::binary);int d=f.size();
  for(int a:{d,n,omit})out.write((char*)&a,4);
  for(auto &row:f)out.write((char*)row.data(),4*n);
  if(!out)throw 6;
  cout<<"generator fixed counts";
  for(int j=0;j<n;j++){int count=0;for(int i=0;i<d;i++)count+=(f[i][j]==i);cout<<" "<<count;}
  cout<<endl;
 }catch(int e){cout<<"stop "<<e<<" live "<<tc.live<<" created "<<tc.p.size()-1<<endl;}
}
"""
cc = shutil.which("c++") or shutil.which("g++")
(work/"f.cpp").write_text(src)
subprocess.run([cc,"-std=c++17","-O3",str(work/"f.cpp"),"-o",str(work/"f")], check=True)
start = time.monotonic()
for lens,arm,secs in [((4,3,2),0,30),((5,3,2),0,110),((4,4,2),0,105)]:
    dest = work/("fi23.bin" if lens==(4,3,2) else "fi24.bin")
    cmd = [str(work/"f"),*map(str,lens),str(arm),"1500000",str(dest)]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=secs, check=True)
        print(lens, p.stdout, p.stderr[-300:], flush=True)
    except subprocess.TimeoutExpired as e:
        print(lens,"timeout", (e.stderr or b"")[-300:], flush=True)
    if dest.name=="fi24.bin" and dest.exists():
        break
print("seconds:", round(time.monotonic()-start,1), flush=True)
```
