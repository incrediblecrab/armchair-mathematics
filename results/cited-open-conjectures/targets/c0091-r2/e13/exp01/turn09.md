```python
# Target the sole FF-free four-rejection at order 22. Exhaust its order-26
# descendants under two successive cubic edge expansions: subdivide two
# distinct edges and join the subdivision vertices. Adjacent edges are allowed.
# Count labelled expansion histories, not histories as isomorphism classes.
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx
from pysat.solvers import Solver

root = nx.from_graph6_bytes(b"UF???[?PK@@C?A?@????Fg?@_?GS??K?C?A_??WG")
assert len(root)==22 and not list(nx.bridges(root))
E=sorted(tuple(sorted(e)) for e in root.edges)
ix={e:i for i,e in enumerate(E)}
aut=list(nx.isomorphism.GraphMatcher(root,root).isomorphisms_iter())
acts=[tuple(ix[tuple(sorted((p[u],p[v])))] for u,v in E) for p in aut]
left=set(combinations(range(33),2)); orbits=[]
while left:
    i,j=min(left)
    orb={tuple(sorted((p[i],p[j]))) for p in acts}
    assert orb<=left
    orbits.append((i,j,len(orb)))
    left-=orb
print("root automorphisms; first-step pair orbits; labelled pairs:",
      len(aut),len(orbits),sum(w for _,_,w in orbits),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
#include <utility>
using namespace std;
using E=vector<pair<int,int>>;
int N,A[26][3],c[26],deg[26];
bool valid(int u,int a){
 for(int i=0;i<3;i++){int v=A[u][i];if(c[v]==a)return false;
  int mask=1<<a,blanks=0;
  for(int j=0;j<3;j++){int t=A[v][j];if(t==u)continue;
   if(c[t]<0)blanks++;else mask|=1<<c[t];
  }
  int k=__builtin_popcount((unsigned)mask);
  if(k>2||(!blanks&&k!=2))return false;
 }
 return true;
}
bool dfs(int todo,int hi){
 if(!todo)return true;
 int bv=-1,bm=0,bc=5;
 for(int u=0;u<N;u++)if(c[u]<0){
  int m=0;for(int a=0;a<=min(3,hi+1);a++)if(valid(u,a))m|=1<<a;
  int n=__builtin_popcount((unsigned)m);if(!n)return false;
  if(n<bc){bc=n;bv=u;bm=m;if(n==1)break;}
 }
 for(;bm;bm&=bm-1){int a=__builtin_ctz((unsigned)bm);c[bv]=a;
  if(dfs(todo-1,max(hi,a)))return true;}
 c[bv]=-1;return false;
}
bool solve(E const&e,int n){
 N=n;fill(deg,deg+n,0);fill(c,c+n,-1);
 for(auto [u,v]:e){A[u][deg[u]++]=v;A[v][deg[v]++]=u;}
 for(int u=0;u<n;u++)assert(deg[u]==3);
 c[0]=0;c[A[0][0]]=1;
 if(!dfs(n-2,1))return false;
 for(int u=0;u<n;u++){int m=0;for(int v:A[u]){assert(c[u]!=c[v]);m|=1<<c[v];}
  assert(__builtin_popcount((unsigned)m)==2);}
 return true;
}
E grow(E const&e,int i,int j,int n){
 E f;
 for(int k=0;k<(int)e.size();k++){auto [u,v]=e[k];
  if(k==i||k==j){int w=n+(k==j);f.emplace_back(u,w);f.emplace_back(v,w);}
  else f.push_back(e[k]);
 }
 f.emplace_back(n,n+1);return f;
}
int main(){
 E e;int u,v;
 for(int h=0;h<33;h++){assert(scanf("%d%d",&u,&v)==2);e.emplace_back(u,v);}
 assert(!solve(e,22));
 int i,j,w;long long all=0,bad=0,actual=0;
 while(scanf("%d%d%d",&i,&j,&w)==3){
  E f=grow(e,i,j,22);assert(solve(f,24));
  for(int a=0;a<36;a++)for(int b=a+1;b<36;b++){
   E g=grow(f,a,b,24);actual++;all+=w;
   if(!solve(g,26)){bad+=w;printf("R %d %d %d %d\n",i,j,a,b);}
  }
 }
 printf("counts %lld %lld %lld\n",actual,all,bad);
}
'''
with TemporaryDirectory() as td:
    f=Path(td)/"test.cpp";f.write_text(src);exe=td+"/test"
    subprocess.run(["g++","-O3","-std=c++17",str(f),"-o",exe],check=True)
    data="\n".join(" ".join(map(str,row)) for row in E+orbits)+"\n"
    out=subprocess.run([exe],input=data,text=True,capture_output=True,check=True,timeout=240)
print(out.stdout.splitlines()[-1],flush=True)

def grow(e,i,j,n):
    f=[]
    for h,(u,v) in enumerate(e):
        if h in (i,j):
            w=n+int(h==j); f.extend([(u,w),(v,w)])
        else:f.append((u,v))
    return f+[(n,n+1)]

def unrestricted(G):
    # Equivalence-relation encoding, independent of the four-colour DFS.
    pairs={p:i+1 for i,p in enumerate(combinations(range(len(G)),2))}
    def eq(u,v):return pairs[tuple(sorted((u,v)))]
    cs=[[-eq(u,v)] for u,v in G.edges]
    for a,b,c in combinations(range(len(G)),3):
        x,y,z=eq(a,b),eq(a,c),eq(b,c)
        cs.extend([[-x,-y,z],[-x,-z,y],[-y,-z,x]])
    for v in G:
        a,b,c=G[v];p=[eq(a,b),eq(b,c),eq(c,a)]
        cs.append(p);cs.extend([[-x,-y] for x,y in combinations(p,2)])
    with Solver(name="g4",bootstrap_with=cs,with_proof=True) as S:
        if not S.solve():return None,len(S.get_proof())
        M=set(S.get_model())
    w=[min([v]+[u for u in range(v) if eq(u,v) in M]) for v in range(len(G))]
    assert all(w[u]!=w[v] for u,v in G.edges)
    assert all(len({w[u] for u in G[v]})==2 for v in G)
    return w,None

def fourproof(G):
    def x(v,i):return 1+4*v+i
    cs=[]
    for v in range(len(G)):
        cs.append([x(v,i) for i in range(4)])
        cs.extend([[-x(v,i),-x(v,j)] for i,j in combinations(range(4),2)])
        a,b,c=sorted(G[v])
        cs.extend([[-x(a,i),-x(b,i),-x(c,i)] for i in range(4)])
        cs.extend([[-x(a,i),-x(b,j),-x(c,k)] for i,j,k in permutations(range(4),3)])
    for u,v in sorted(tuple(sorted(e)) for e in G.edges):
        cs.extend([[-x(u,i),-x(v,i)] for i in range(4)])
    with Solver(name="g4",bootstrap_with=cs,with_proof=True) as S:
        assert not S.solve()
        return S.get_proof()

reps=[];multip=Counter()
for line in out.stdout.splitlines():
    if not line.startswith("R "):continue
    i,j,a,b=map(int,line.split()[1:])
    G=nx.Graph();G.add_nodes_from(range(26));G.add_edges_from(grow(grow(E,i,j,22),a,b,24))
    assert nx.is_connected(G) and not list(nx.bridges(G))
    h=next((k for k,H in enumerate(reps) if nx.is_isomorphic(G,H)),len(reps))
    if h==len(reps):
        reps.append(G);w,p=unrestricted(G)
        code=nx.to_graph6_bytes(G,header=False).strip().decode()
        print("new four-reject:",code,"history",(i,j,a,b),
              "unrestricted witness / UNSAT proof-line count:",w,p,flush=True)
        if w is not None:print("four-colour DRUP:",fourproof(G),flush=True)
    multip[h]+=next(z for s,t,z in orbits if (s,t)==(i,j))
print("nonisomorphic four-rejects and labelled history multiplicities:",len(reps),dict(multip))
```
