```python
# Enumerate the small shores of bridgeless two-edge cuts independently of
# a cubic census. In the cubic multigraph obtained by restoring the marker,
# some perfect matching avoids the marker (the all-1/3 fractional perfect
# matching is a convex combination of perfect matchings). Removing the marker
# from its complementary 2-factor leaves a port-to-port path and simple cycles.
import subprocess, tempfile
from pathlib import Path
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
int n,p,A[18][4],d[18],mate[18],lab[18],ordr[18],col[18];
vector<int> cycles;
set<string> seen;
map<int,int> masks;
map<int,string> example;
string best;
void add(int a,int b){A[a][d[a]++]=b;A[b][d[b]++]=a;}
void del(int a,int b){--d[a];--d[b];}
bool adj(int a,int b){return find(A[a],A[a]+d[a],b)!=A[a]+d[a];}
void canon(int at,int used,string &s){
 if(at==used){if(used==n&&(best.empty()||s<best))best=s;return;}
 int u=ordr[at],vs[3],k=0;
 for(int i=0;i<d[u];i++)if(lab[A[u][i]]<0)vs[k++]=A[u][i];
 sort(vs,vs+k);
 do{
  for(int j=0;j<k;j++){lab[vs[j]]=used+j;ordr[used+j]=vs[j];}
  int row[3];
  for(int j=0;j<d[u];j++)row[j]=lab[A[u][j]];
  sort(row,row+d[u]);size_t l=s.size();
  for(int j=0;j<d[u];j++)s+=char('A'+row[j]);
  if(best.empty()||best.compare(0,s.size(),s)>=0)canon(at+1,used+k,s);
  s.resize(l);for(int j=0;j<k;j++)lab[vs[j]]=-1;
 }while(next_permutation(vs,vs+k));
}
bool bridgefree(){
 // Check all cuts of size one in the closure, including a parallel marker.
 int tm=0,t[18]={},lo[18]={};bool ok=true;
 auto f=[&](auto &self,int u,int par)->void{
  t[u]=lo[u]=++tm;bool skip=false;
  for(int j=0;j<d[u];j++){int v=A[u][j];
   if(v==par&&!skip){skip=true;continue;}
   if(!t[v]){self(self,v,u);if(lo[v]>t[u])ok=false;lo[u]=min(lo[u],lo[v]);}
   else lo[u]=min(lo[u],t[v]);
  }
 };
 add(0,p-1);f(f,0,-1);del(0,p-1);
 return ok&&tm==n;
}
// Test the ternary exactly-two condition directly on a partially filled row.
bool okrow(int u){
 int bit=0,blanks=0;
 for(int j=0;j<3;j++){int c=col[A[u][j]];if(c<0)blanks++;else bit|=1<<c;}
 int k=__builtin_popcount(unsigned(bit));return k<=2&&(blanks||k==2);
}
bool valid(int u,int c){
 col[u]=c;bool ok=true;
 for(int j=0;j<3&&ok;j++){int v=A[u][j];
  ok=(col[v]!=c&&(v>=n||okrow(v)));
 }
 col[u]=-1;return ok;
}
bool solve(int left){
 if(!left)return true;
 int bv=-1,bm=0,bc=5;
 for(int i=0;i<n;i++)if(col[i]<0){
  int m=0;for(int a=0;a<4;a++)if(valid(i,a))m|=1<<a;
  int k=__builtin_popcount(unsigned(m));if(!k)return false;
  if(k<bc){bc=k;bv=i;bm=m;if(k==1)break;}
 }
 for(int a=0;a<4;a++)if(bm>>a&1){
  col[bv]=a;if(solve(left-1))return true;
 }
 col[bv]=-1;return false;
}
int relation(){
 const char*w[]={"0011","0012","0110","0112","0120","0122","0123"};
 A[0][2]=n;A[p-1][2]=n+1;int m=0;
 for(int i=0;i<7;i++){
  fill(col,col+n+2,-1);col[n]=w[i][2]-48;col[n+1]=w[i][3]-48;
  int a=w[i][0]-48,b=w[i][1]-48;
  if(!valid(0,a))continue;col[0]=a;
  if(!valid(p-1,b))continue;col[p-1]=b;
  if(solve(n-2))m|=1<<i;
 }
 return m;
}
void record(){
 if(!bridgefree())return;
 fill(lab,lab+n,-1);lab[0]=0;lab[p-1]=1;ordr[0]=0;ordr[1]=p-1;
 string s;best.clear();canon(0,2,s);
 if(!seen.insert(best).second)return;
 int m=relation();masks[m]++;example.emplace(m,best);
}
void matching(){
 int u=0;while(u<n&&mate[u]>=0)u++;
 if(u==n){record();return;}
 for(int v=u+1;v<n;v++)if(mate[v]<0&&!adj(u,v)){
  mate[v]=u;mate[u]=v;add(u,v);matching();del(u,v);mate[u]=mate[v]=-1;
 }
}
void rings(int left,int start){
 if(!left){
  fill(d,d+n,0);fill(mate,mate+n,-1);
  for(int i=1;i<p;i++)add(i-1,i);
  int b=p;for(int c:cycles){for(int i=0;i<c;i++)add(b+i,b+(i+1)%c);b+=c;}
  matching();return;
 }
 for(int c=start;c<=left;c++){cycles.push_back(c);rings(left-c,c);cycles.pop_back();}
}
int main(){
 for(n=4;n<=14;n+=2){
  seen.clear();masks.clear();example.clear();
  for(p=2;p<=n;p++)rings(n-p,3);
  cout<<n;for(auto [m,c]:masks)cout<<" "<<m<<":"<<c<<":"<<example[m];cout<<endl;
 }
}'''
with tempfile.TemporaryDirectory() as td:
    f=Path(td)/"shores.cpp"
    f.write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(f),"-o",td+"/shores"],check=True)
    out=subprocess.check_output([td+"/shores"],text=True,timeout=260)
from itertools import product
from collections import Counter
import networkx as nx
words=("0011","0012","0110","0112","0120","0122","0123")
def bit(w):
    s=[]
    for a in w:
        if a not in s:s.append(a)
    return 1<<words.index(''.join(str(s.index(a)) for a in w))
def compatible(m,r):
    return any(m&(1<<i) and r&bit(w[2:]+w[:2]) for i,w in enumerate(words))
# A partial colouring of the opposite shore determines one of these sets
# of independently available boundary words (two choices at each port).
K=range(4)
ctx=[(p,tuple(x for x in K if x!=p and len({i,j,x})==2))
     for p,i,j in product(K,repeat=3) if p not in (i,j)]
profiles={sum(set(bit((x,y,p,q)) for x,y in product(X,Y)))
          for (p,X),(q,Y) in product(ctx,repeat=2)}
def accept(m):return {h for h in profiles if h&m}
byorder={}
for row in out.splitlines():
    n,*terms=row.split();n=int(n);M={}
    for t in terms:
        mask,num,key=t.split(":");mask=int(mask)
        M[mask]=int(num)
        if mask not in {m for D in byorder.values() for m in D}:
            G=nx.Graph()
            j=0
            for u in range(n):
                for _ in range(2 if u<2 else 3):
                    G.add_edge(u,ord(key[j])-65);j+=1
            g=nx.to_graph6_bytes(G,nodes=sorted(G),header=False).strip().decode()
            print("mask/new example: order, mask, graph6 (ports are the degree-two vertices):",n,mask,g)
    byorder[n]=M
    print("order; counts of path-start-oriented representatives by four-mask:",n,M)
print("distinct labelled-context orbit masks:",sorted(profiles))
for s in (6,8,10,12):
    # If some replacement of order s-2 accepts only contexts accepted by
    # m, its bridgeless order-24 completion grants a four-colouring.
    good={m:next((r for r in byorder[s-2] if accept(r)<=accept(m)),None)
          for m in byorder[s]}
    print("small shore order; mask -> order-(s-2) dominating certificate:",s,good)
bad=[(m,r) for m,r in product(byorder[12],byorder[14]) if not compatible(m,r)]
print("12+14 incompatible mask pairs:",bad)
```
