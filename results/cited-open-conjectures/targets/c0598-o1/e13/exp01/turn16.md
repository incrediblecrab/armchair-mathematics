```python
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx

# For two parked square vertices the ENTIRE robber territory is known
# once the three cells i, j, ij are specified. Unlike a completion
# abstraction, there is no unnamed robber type in this subgame.
atlas = [[] for _ in range(8)]
for g in nx.graph_atlas_g():
    n = len(g)
    if 4 <= n <= 7:
        atlas[n].append([sum(1 << v for v in g[u]) for u in range(n)])

def square(d):
    return [sum(1 << j for j in range(4) if j != i and
                ((i-j)%2 or d & (1 if i%2 == 0 else 2))) for i in range(4)]

def edgeorbits(d):
    A = square(d)
    aut = [p for p in permutations(range(4)) if all(
        ((A[i] >> j) ^ (A[p[i]] >> p[j])) & 1 == 0 for i,j in combinations(range(4),2))]
    result = {}
    for i,j in combinations(range(4),2):
        result[i,j] = min(tuple(sorted((p[i],p[j]))) for p in aut)
    return result

classes = [(d,i,j) for d in (0,1,3) for i,j in sorted(set(edgeorbits(d).values()))]
data = [str(len(classes))]
for d,i,j in classes:
    data.append(" ".join(map(str,(d,i,j,*square(d)))))
for n in range(4,8):
    data.append(str(len(atlas[n])))
    data.extend(" ".join(map(str,row)) for row in atlas[n])

src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using I=vector<int>;using C=array<int,3>;
int wt(int s){return __builtin_popcount((unsigned)s);}
int ct(int s){return __builtin_ctz((unsigned)s);}
bool path(const I&A,int v,int ban,int depth){
 if(depth==6)return true;
 for(int s=A[v]&~ban;s;s&=s-1){int w=ct(s);
  if(path(A,w,ban|A[v]|(1<<w),depth+1))return true;}
 return false;
}
bool p6(const I&A){for(int v=0;v<(int)A.size();v++)if(path(A,v,1<<v,1))return true;return false;}
struct Case{int d,i,j;I sq;};
struct Game{
 int n,low,u,v;I graph;
 Game(I A,int n,int u,int v):n(n),low((1<<n)-1),u(u),v(v),graph(A){}
 bool win()const{
  int m=graph.size();
  array<int,13> W={},dom={},moves={},h={};
  if(m>13)abort();
  for(int z=0;z<m;z++){
   h[z]=graph[z]|(1<<z);
   W[z]=low&~(h[z]>>4);
  }
  // Multisets {u,v,z}->{u,v,t}; guards are continuously OCCUPIED,
  // but no cop identity is frozen. A perfect matching is necessary
  // and sufficient for the three simultaneous legal moves.
  for(int z=0;z<m;z++)for(int t=0;t<m;t++){
   C a={u,v,z},b={u,v,t};sort(b.begin(),b.end());
   do{if((h[a[0]]>>b[0]&1)&&(h[a[1]]>>b[1]&1)&&(h[a[2]]>>b[2]&1)){
    moves[z]|=1<<t;break;}}while(next_permutation(b.begin(),b.end()));
  }
  for(;;){
   for(int z=0;z<m;z++){
    if(!W[z])return false;
    dom[z]=0;for(int s=W[z];s;s&=s-1)dom[z]|=h[4+ct(s)]>>4;
   }
   bool changed=false;for(int z=0;z<m;z++){
    int f=W[z];for(int s=moves[z];f&&s;s&=s-1)f&=dom[ct(s)];
    changed|=f!=W[z];W[z]=f;
   }
   if(!changed)return true;
  }
 }
};
bool below(C p,C q){return p[0]<=q[0]&&p[1]<=q[1]&&p[2]<=q[2];}
int main(){
 int nc;cin>>nc;vector<Case> cases(nc);
 for(auto &c:cases){cin>>c.d>>c.i>>c.j;c.sq.resize(4);for(int&v:c.sq)cin>>v;}
 vector<vector<I>> atlas(8);
 for(int n=4;n<=7;n++){
  int ng;cin>>ng;while(ng--){I a(n);for(int&v:a)cin>>v;atlas[n].push_back(a);}
 }
 for(auto &c:cases){
  int i=c.i,j=c.j,gm=15^(1<<i)^(1<<j),u=ct(gm),v=ct(gm&(gm-1));
  vector<C> mins;long long tests=0,local=0,extensions=0;
  for(int n=4;n<=7;n++){
   int low=(1<<n)-1;
   // Disconnected residuals are included. Chordal residuals cannot
   // support a win against even one mobile cop, component by component.
   for(auto&a:atlas[n]){
    bool hole=false;
    for(int sub=1;sub<=low&&!hole;sub++)if(wt(sub)>=4&&wt(sub)<=6){
     bool ok=true;for(int s=sub;s;s&=s-1)if(wt(a[ct(s)]&sub)!=2){ok=false;break;}
     if(ok){int reach=sub&-sub;for(int s=reach;s;){int bit=s&-s;s^=bit;int add=a[ct(bit)]&sub&~reach;s|=add;reach|=add;}hole=reach==sub;}
    }
    if(!hole)continue;
    for(int x=1;x<low;x++)for(int y=(low^x);y;y=(y-1)&(low^x)){
     int both=low^x^y;if(!both)continue;
     C key={wt(x),wt(y),wt(both)};
     if(any_of(mins.begin(),mins.end(),[&](C p){return below(p,key);}))continue;
     ++tests;I A=c.sq;A.resize(n+4);
     for(int z=0;z<n;z++){
      A[4+z]=a[z]<<4;
      if(!(y>>z&1)){A[4+z]|=1<<i;A[i]|=1<<(4+z);}
      if(!(x>>z&1)){A[4+z]|=1<<j;A[j]|=1<<(4+z);}
     }
     if(p6(A)||!Game(A,n,u,v).win())continue;
     ++local;
     // Every still-open palette contains ALL proper nonempty masks.
     // Each exterior cell meeting a guard must admit some representative
     // without destroying this same stationary evasion. We do not assume
     // different existential choices of its residual neighbors coexist.
     bool ok=true;
     for(int mask=1;mask<15&&ok;mask++)if(mask&gm){
      ok=false;
      for(int s=0;s<=low;s++){
       I B=A;int t=mask|(s<<4),w=B.size();B.push_back(t);
       for(int l=t;l;l&=l-1)B[ct(l)]|=1<<w;
       ++extensions;
       if(!p6(B)&&Game(B,n,u,v).win()){ok=true;break;}
      }
     }
     if(ok){
      mins.push_back(key);
      cout<<"witness "<<c.d<<" "<<i<<" "<<j<<" "<<key[0]<<" "<<key[1]<<" "<<key[2]
          <<" atlas-adjacencies";for(int s:a)cout<<" "<<s;cout<<" singleton sets "<<x<<" "<<y<<endl;
     }
    }
   }
  }
  cout<<"MIN "<<c.d<<" "<<i<<" "<<j;
  for(C p:mins)cout<<" "<<p[0]<<","<<p[1]<<","<<p[2];cout<<endl;
  cout<<"work "<<tests<<" colored residuals not implied by an earlier witness, "<<local
      <<" local passes, "<<extensions<<" individually tested outside representatives"<<endl;
 }
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/'res.cpp').write_text(src)
    subprocess.run(['c++','-O3','-std=c++17',str(p/'res.cpp'),'-o',str(p/'res')],check=True)
    output=subprocess.run([str(p/'res')],input="\n".join(data),text=True,
                          capture_output=True,check=True,timeout=240).stdout
print(output,flush=True)
mins={}
for line in output.splitlines():
    if line.startswith("MIN "):
        _,d,i,j,*triples=line.split()
        mins[int(d),int(i),int(j)]=[tuple(map(int,t.split(','))) for t in triples]

# Minimize order over all square-cell multiplicities that survive the six
# local exclusions. Counts above seven are unrestricted, not extrapolated.
def admissible(d,i,j,x,y,b):
    if x+y+b>7: return True
    A=square(d)
    for p in permutations(range(4)):
        if not all(((A[k]>>l)^(A[p[k]]>>p[l]))&1==0 for k,l in combinations(range(4),2)):continue
        ii,jj=p[i],p[j]
        if (d,min(ii,jj),max(ii,jj)) not in mins:continue
        a,c=(x,y) if ii<jj else (y,x)
        if any(s<=a and t<=c and u<=b for s,t,u in mins[d,min(ii,jj),max(ii,jj)]):
            return True
    return False

for rain,d,full in [(0,0,False),(0,0,True),(0,3,True),(1,0,True),(1,1,True),(1,3,True)]:
    best=100; examples=[]; checked=0
    for X in product(range(1,8),repeat=4):
        # If two colors have unique private vertices then their two
        # winning vertices are adjacent to every winning vertex in the
        # other two colors. A required winning edge between those latter
        # colors completes a rainbow K4.
        if not rain and X.count(1)>1:continue
        if 4+sum(X)+6+4+int(full)>best:continue
        B=tuple(next(b for b in range(1,8) if admissible(d,i,j,X[i],X[j],b))
                for i,j in combinations(range(4),2))
        order=4+sum(X)+sum(B)+4+int(full)
        checked+=1
        if order<best:best=order;examples=[]
        if order==best:examples.append((X,B))
    # Clipping an 8-or-larger singleton count at 7 cannot make any pair
    # constraint fail: its residual still has at least nine vertices.
    print("rainbow",rain,"diagonals",d,"15 present",full,
          "certified order lower bound",best,"minimizing labeled count patterns",len(examples),
          "first (singletons; pairs 01,02,03,12,13,23)",examples[0])
```
