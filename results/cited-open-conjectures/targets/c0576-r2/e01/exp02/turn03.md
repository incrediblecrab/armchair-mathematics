```python
# Search all simple leg graphs, with no bound on the number of legs.
# The empty flag gives a fractional vertex cover of the d_ij with budget
# A=a-sum(c). A minimum cover has half-integral coordinates: a component
# of tight edge equations is pinned by a zero coordinate or by an odd cycle.
# Write y_i for twice its coordinates, padding with an isolated leg to spend
# exactly 2A. Thus the active (c_i,y_i) form a partition of 2a by 2c_i+y_i.
import os, shutil, subprocess, tempfile
src = r'''
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Z=long long;
struct Leg{int c,y;};
struct Option{int d,q,v;};
struct Group{int i,j;vector<Option> opt;};
struct Chosen{int i,j,d;};
vector<Leg> types,p;
vector<Group> g;
vector<Chosen> path;
vector<int> cap,sq,sv,upper;
int a; Z partitions,nodes;
int C2(int x){return x*(x-1)/2;}
int C3(int x){return x*(x-1)*(x-2)/6;}
void dfs(int k,int q,int v){
 ++nodes;
 if(v<=0)return; // All further edges have strictly positive volume cost.
 if(q<0){
  cout<<"CANDIDATE a,Q,V "<<a<<" "<<q<<" "<<v<<" (c,2cover):";
  for(auto u:p)cout<<" ("<<u.c<<","<<u.y<<")";
  cout<<" edges (j=-1 is a distinct fresh zero leg each time):";
  for(auto e:path)cout<<" ("<<e.i<<","<<e.j<<","<<e.d<<")";
  cout<<endl;exit(0);
 }
 if(k==(int)g.size() || upper[k]<=q ||
    Z(v-1)*sq[k]<=Z(q)*sv[k])return;
 auto &b=g[k];int i=b.i,j=b.j;
 for(auto e:b.opt){
  int di=e.d+(j<0?0:p[j].c),dj=e.d+p[i].c;
  if(di>cap[i] || (j>=0 && dj>cap[j]))continue;
  int lim=j<0?cap[i]/di:1;
  for(int m=1;m<=lim;m++){
   cap[i]-=di;if(j>=0)cap[j]-=dj;
   path.push_back({i,j,e.d});
   dfs(k+1,q-m*e.q,v-m*e.v);
  }
  path.resize(path.size()-lim);cap[i]+=lim*di;if(j>=0)cap[j]+=lim*dj;
 }
 dfs(k+1,q,v);
}
void test(){
 ++partitions;int n=p.size(),q=C3(a-1),v=a*a*a;
 cap.clear();g.clear();
 for(auto u:p){
  int c=u.c;cap.push_back(a-c);
  q-=C3(c)+(a-1-c)*C2(c);v-=3*a*c*c-2*c*c*c;
 }
 if(v<=0)return;
 for(int i=0;i<n;i++)for(int j=-1;j<i;j++){
  int x=p[i].c,y=j<0?0:p[j].c;
  int dmax=min((p[i].y+(j<0?0:p[j].y))/2,a-x-y);
  Group b{i,j,{}};
  for(int d=dmax;d>=1;d--){
   int eq=C3(d)+(x+y)*C2(d)+x*y*d;
   if(!eq)continue; // Deleting this edge preserves Q and increases V.
   int ev=d*d*d+3*(x+y)*d*d+6*x*y*d;
   if(j<0)g.push_back({i,j,{{d,eq,ev}}});
   else b.opt.push_back({d,eq,ev});
  }
  if(!b.opt.empty())g.push_back(b);
 }
 int m=g.size();
 upper.assign(m+1,0);sq.assign(m+1,0);sv.assign(m+1,1);
 for(int k=m-1;k>=0;k--){
  int u=0;sq[k]=sq[k+1];sv[k]=sv[k+1];
  for(auto e:g[k].opt){
   if(Z(e.q)*sv[k]>Z(sq[k])*e.v){sq[k]=e.q;sv[k]=e.v;}
   int lim=g[k].j<0?cap[g[k].i]/e.d:1;
   u=max(u,e.q*lim);
  }
  upper[k]=upper[k+1]+u;
 }
 dfs(0,q,v);
}
void gen(int start,int rem){
 if(!rem){test();return;}
 for(int j=start;j<(int)types.size();j++){
  auto u=types[j];int w=2*u.c+u.y;if(w>rem)break;
  p.push_back(u);gen(j,rem-w);p.pop_back();
 }
}
int main(){
 auto t0=chrono::steady_clock::now();
 for(a=1;a<=16;a++){
  types.clear();for(int w=1;w<=2*a;w++)
   for(int c=0;2*c<=w;c++)types.push_back({c,w-2*c});
  partitions=nodes=0;gen(0,2*a);
  double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  cout<<"a="<<a<<" active multisets="<<partitions<<" DFS nodes="<<nodes
      <<" negative with V>0: 0; cumulative seconds="<<sec<<endl;
  if(sec>65)break;
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    f=os.path.join(td,'allgraphs.cpp'); exe=os.path.join(td,'allgraphs')
    with open(f,'w') as w: w.write(src)
    subprocess.run([shutil.which('g++') or 'clang++','-O2','-std=c++17',f,'-o',exe],check=True)
    subprocess.run([exe],check=True)
```
