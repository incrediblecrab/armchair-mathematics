```python
from itertools import combinations
from collections import Counter
import os, shutil, subprocess, tempfile
import networkx as nx

# Close the "skipped parent" gap at Delta=9: adding a vertex need not
# preserve cop number. Enumerate THREE arbitrary vertices over Petersen,
# not just extensions of a twelve-vertex three-cop graph.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using G=vector<int>;
int pc(int s){return __builtin_popcount((unsigned)s);}
int ix(int s){return __builtin_ctz((unsigned)s);}
void edge(G& a,int i,int j){a[i]|=1<<j;a[j]|=1<<i;}
G grow(G a,int s){int n=a.size();a.push_back(s);for(;s;s&=s-1)a[ix(s)]|=1<<n;return a;}
bool connected(const G&a){int s=1,p=0;while(s!=p){p=s;for(int z=p;z;z&=z-1)s|=a[ix(z)];}return pc(s)==(int)a.size();}
vector<char> rows(const G&a,bool pendant=false){
 int n=a.size(),F=(1<<n)-1;vector<char> ok(F+1,1);
 for(int z=1;z<=F;++z){
  int k=pc(z);if(k!=5&&!(pendant&&k==4))continue;
  int degsum=0;bool valid=true;
  for(int s=z;s;s&=s-1){int d=pc(a[ix(s)]&z);if(d>2){valid=false;break;}degsum+=d;}
  if(!valid||(k==4?degsum!=6:(degsum!=6&&degsum!=8)))continue;
  vector<int> ends;
  for(int left=z;left;){
   int c=left&-left,p=0;
   while(c!=p){p=c;for(int s=p;s;s&=s-1)c|=a[ix(s)]&z;}
   left&=~c;int end=0;
   for(int s=c;s;s&=s-1)if(pc(a[ix(s)]&c)<=1)end|=s&-s;
   ends.push_back(end);
  }
  if(ends.size()>(k==4?1u:2u))continue;
  auto reject=[&](int pat){int free=F^z,s=free;for(;;){ok[pat|s]=0;if(!s)break;s=(s-1)&free;}};
  for(int x=ends[0];x;x&=x-1)
   if(ends.size()==1)reject(x&-x);
   else for(int y=ends[1];y;y&=y-1)reject((x&-x)|(y&-y));
 }
 return ok;
}
bool escape2(const G&a,int U){
 int n=a.size();int cl[16],T[16][16],Q[16][16],I[16][16],W[16][16];
 for(int i=0;i<n;++i)cl[i]=a[i]|(1<<i);
 for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(!(T[i][j]=U&~(cl[i]|cl[j])))return false;
 for(;;){
  for(int i=0;i<n;++i)for(int j=0;j<n;++j){int q=0;for(int s=T[i][j];s;s&=s-1)q|=cl[ix(s)];Q[i][j]=q&U;}
  for(int i=0;i<n;++i)for(int j=0;j<n;++j){int q=U;for(int s=cl[i];s;s&=s-1)q&=Q[ix(s)][j];I[i][j]=q;}
  bool change=false;
  for(int i=0;i<n;++i)for(int j=0;j<n;++j){int q=T[i][j];for(int s=cl[j];s;s&=s-1)q&=I[i][ix(s)];if(!q)return false;W[i][j]=q;change|=q!=T[i][j];}
  if(!change)return true;
  for(int i=0;i<n;++i)for(int j=0;j<n;++j)T[i][j]=W[i][j];
 }
}
G del(const G&a,int v){G b;for(int i=0;i<(int)a.size();++i)if(i!=v)b.push_back((a[i]&((1<<v)-1))|((a[i]>>(v+1))<<v));return b;}
int main(){
 vector<int> labels;for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)labels.push_back((1<<i)|(1<<j));
 G P(10);for(int i=0;i<10;++i)for(int j=0;j<i;++j)if(!(labels[i]&labels[j]))edge(P,i,j);
 vector<array<int,1024>> maps;array<int,5> per={0,1,2,3,4};
 do{
  array<int,1024> m{};for(int i=0;i<10;++i){int u=0;for(int t=labels[i];t;t&=t-1)u|=1<<per[ix(t)];m[1<<i]=1<<(find(labels.begin(),labels.end(),u)-labels.begin());}
  for(int s=1;s<1024;++s)if(s&(s-1))m[s]=m[s&-s]|m[s&(s-1)];
  maps.push_back(m);
 }while(next_permutation(per.begin(),per.end()));
 auto ok=rows(P);vector<int>S;for(int i=0;i<1024;++i)if(ok[i]&&pc(i)<=9)S.push_back(i);
 int decorated=0,hard=0,skipped=0;
 for(int a:S){
  bool ca=true;for(auto&m:maps)if(m[a]<a)ca=false;if(!ca)continue;
  G B=grow(P,a);auto ok2=rows(B);
  for(int b:S){
   if(b<a)continue;
   bool cb=true;for(auto&m:maps){int x=m[a],y=m[b];if(x>y)swap(x,y);if(make_pair(x,y)<make_pair(a,b)){cb=false;break;}}
   if(!cb)continue;
   for(int e=0;e<2;++e){
    int rb=b|(e<<10);if(!ok2[rb])continue;
    G C=grow(B,rb);if(any_of(C.begin(),C.end(),[](int z){return pc(z)>9;}))continue;
    auto ok3=rows(C);
    for(int c:S){
     if(c<b)continue;
     array<int,3> abc={a,b,c};vector<array<int,3>> perms;
     bool cc=true;
     for(auto&m:maps){
      array<int,3> im={m[a],m[b],m[c]},ord=im;sort(ord.begin(),ord.end());
      if(ord<abc){cc=false;break;}
      if(ord!=abc)continue;
      array<int,3> p={0,1,2};
      do{if(im[p[0]]==a&&im[p[1]]==b&&im[p[2]]==c)perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
     }
     if(!cc)continue;
     for(int f=0;f<4;++f){
      int rc=c|(f<<10);if(!ok3[rc])continue;
      int ed[3][3]={{0,e,f&1},{e,0,f>>1},{f&1,f>>1,0}};
      int key=e+2*f;bool ce=true;
      for(auto p:perms)if(ed[p[0]][p[1]]+2*ed[p[0]][p[2]]+4*ed[p[1]][p[2]]<key){ce=false;break;}
      if(!ce)continue;
      G R=grow(C,rc);
      if(!connected(R)||any_of(R.begin(),R.end(),[](int z){return pc(z)>9;}))continue;
      ++decorated;if(!escape2(R,8191))continue;++hard;
      bool parent=false;for(int v=0;v<13&&!parent;++v){G H=del(R,v);parent=connected(H)&&escape2(H,4095);}
      if(!parent)++skipped;
      printf("R %d",int(parent));for(int z:R)printf(" %d",z);printf("\n");
     }
    }
   }
  }
 }
 printf("counts %d %d %d\n",decorated,hard,skipped);
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert compiler, "C++ compiler unavailable"
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"census.cpp")
    with open(path,"w") as f: f.write(src)
    exe=os.path.join(td,"census")
    subprocess.run([compiler,"-O3","-std=c++17",path,"-o",exe],check=True)
    lines=subprocess.check_output([exe],text=True,timeout=275).splitlines()
buckets={}
missing=[]
hist=Counter()
for line in lines:
    if line.startswith("counts"):
        print("degree 9: Petersen-marked P6-free connected orbits, two-cop escapes, skips every hard parent:",line)
        continue
    parent,*A=map(int,line.split()[1:])
    G=nx.Graph()
    G.add_nodes_from(range(13))
    G.add_edges_from((i,j) for i,j in combinations(range(13),2) if A[i]>>j&1)
    key=(parent,tuple(sorted(G.degree(i) for i in G)))
    bucket=buckets.setdefault(key,[])
    if any(nx.is_isomorphic(G,H) for H in bucket): continue
    bucket.append(G)
    hist[parent]+=1
    if not parent: missing.append(A)
print("distinct hard Petersen-containing residuals, indexed by existence of hard parent:", dict(hist))
print("skipped-parent residuals as 13 masks:",missing)
```
