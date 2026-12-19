```python
import itertools as it
import shutil, subprocess, tempfile
from pathlib import Path
from collections import Counter
import networkx as nx

# Map each expanded graph to a simpler planar graph H. In a core triangle,
# delete a short path if the other two short paths give a walk no longer and
# of the same parity. In a (1,1,1) triangle, replace the three length-2 paths
# by a three-edge star. The original maps to H (the three middle vertices
# map to its center). Every cycle using a star lifts through the corresponding
# old length-2 path, so odd girth cannot decrease. Each prism-vertex triangle
# is facial in the line graph, so the star replacements preserve planarity.
E=[]
for j,i in it.product(range(2),range(5)):
    a,b,s=5*j+(i-1)%5,5*j+i,10+i
    E.extend(((a,s),(s,b),(a,b)))
G=nx.Graph(E)
assert nx.check_planarity(G)[0]
tri=[t for t in it.product(range(1,5),repeat=3) if 2*max(t)<=sum(t)<=9]
edges3=((0,1),(1,2),(0,2))
def contribution(t,S):
    # Maximum 7m-9n contribution with the three terminal inclusion bits
    # fixed, not charging terminals yet. Partial private paths contribute
    # at most zero. A complete path of length d contributes 9-2d.
    # The longer path on each core edge always gives a negative contribution.
    if t==(1,1,1):
        return max(0,7*S.bit_count()-9)
    ds=[min(2*p,9-2*p) for p in t]
    drop=[i for i,d in enumerate(ds) if 2*d>=sum(ds) and sum(ds)%2==0]
    assert len(drop)<=1
    return sum(9-2*d for i,(d,(x,y)) in enumerate(zip(ds,edges3))
               if i not in drop and (S>>x)&(S>>y)&1)
score=[contribution(t,7) for t in tri]
worst=[max(contribution(t,s) for t in tri for s in range(8) if s.bit_count()==k)
       for k in range(4)]
print("local maximum contribution by selected terminal count",worst,
      "full-triangle score histogram",sorted(Counter(score).items()),flush=True)
print("types with score >=12",[(t,z) for t,z in zip(tri,score) if z>=12])
blocks=[sum(1<<x for x in set(it.chain.from_iterable(E[i:i+3]))) for i in range(0,30,3)]
proper=[sum(worst[(s&v).bit_count()] for v in blocks)-9*s.bit_count()
        for s in range(1,(1<<15)-1)]
print("maximum 7m-9n upper bound over nonempty proper terminal sets",
      max(proper),"number attaining it",proper.count(max(proper)))
assert max(proper)<=0 and worst[0]==0
# Thus every profile with total triangle score <=135 has mad(H)<=18/7.
# Paper Corollary 1 gives chi_f(H)<=7/3. Only score >135 needs mask search.
counts=Counter({(score[tri.index((4,4,1))],2):1})
for _ in range(9):
    d=Counter()
    for (s,u),n in counts.items():
        for t,z in zip(tri,score):d[s+z,u+t.count(4)]+=n
    counts=d
raw=Counter()
for (s,u),n in counts.items():
    if s>135:raw[u]+=n
print("exact residual profile counts before odd-girth filter, by units",sorted(raw.items()),
      "out of",42**9,flush=True)

# A violating cycle has length <=7. A chord splits it into two odd cycles
# using complementary chord paths, with total length <=16. Thus it suffices
# to check the chordless core cycles with at most seven edges.
eid={tuple(sorted(e)):i for i,e in enumerate(E)}
cycles=[]
def dfs(path):
    u=path[-1]
    for v in G[u]:
        if v==path[0] and len(path)>=3 and path[1]<u:
            if G.subgraph(path).number_of_edges()==len(path):
                cycles.append([eid[tuple(sorted(e))] for e in zip(path,path[1:]+path[:1])])
        elif v>path[0] and v not in path and len(path)<7:dfs(path+[v])
for u in G:dfs([u])
def init(x):
    return '{'+','.join(map(init,x))+'}' if isinstance(x,(list,tuple)) else str(x)
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
const int E[30][2]=EDGES,tri[42][3]=TRI,score[42]=SCORES;
vector<vector<int>> cycles=CYCLES;
array<int,30> p;
int M[35],idx[128],nb[15][4],ed[15][4],A[15],g[15];
U compat[5][35];
long long raw[21],eligible[21],failed[21],scorehist[141];
bool shown;
bool color(array<U,15> D,unsigned todo){
    while(todo){
        int u=__builtin_ctz(todo);todo&=todo-1;
        int x=__builtin_ctzll(D[u]);
        for(int j=0;j<4;j++){
            int v=nb[u][j];U n=D[v]&compat[p[ed[u][j]]][x];
            if(!n)return false;
            if(n!=D[v]){D[v]=n;if(!(n&(n-1)))todo|=1u<<v;}
        }
    }
    int w=-1,m=36;
    for(int v=0;v<15;v++){
        int n=__builtin_popcountll(D[v]);
        if(n>1&&n<m){m=n;w=v;}
    }
    if(w<0){
        for(int i=0;i<15;i++)A[i]=M[__builtin_ctzll(D[i])];
        for(int e=0;e<30;e++){
            int r=__builtin_popcount(A[E[e][0]]&A[E[e][1]]);
            if(r<max(0,3-p[e])||r>4-p[e])abort();
        }
        return true;
    }
    for(U z=D[w];z;z&=z-1){D[w]=z&-z;if(color(D,1u<<w))return true;}
    return false;
}
void walk(int d,int s,int units){
    if(d==10){
        raw[units]++;
        for(const auto &c:cycles){
            int z=0,m=9;
            for(int e:c){int q=p[e];z+=min(2*q,9-2*q);m=min(m,abs(9-4*q));}
            if(z+(z%2?0:m)<9)return;
        }
        eligible[units]++;scorehist[s]++;
        array<U,15> D;D.fill((U(1)<<35)-1);
        D[10]=U(1)<<idx[7];D[4]=U(1)<<idx[56];
        D[0]=(U(1)<<idx[56])|(U(1)<<idx[88]);
        if(!color(D,(1u<<10)|(1u<<4))){
            if(++failed[units]<=3){cout<<"UNSCALED_FAIL ";for(int x:p)cout<<x;cout<<endl;}
        }else if(!shown){
            cout<<"EXAMPLE ";for(int x:p)cout<<x;cout<<" score "<<s<<" rim_and_spoke_triples";
            for(int x:A)cout<<" "<<x;cout<<endl;shown=true;
        }
        return;
    }
    for(int h=0;h<42;h++){
        int ns=s+score[h];if(ns+14*(9-d)<=135)continue;
        int nu=units;
        for(int j=0;j<3;j++){p[3*d+j]=tri[h][j];nu+=tri[h][j]==4;}
        walk(d+1,ns,nu);
    }
}
int main(){
    int k=0;
    for(int x=0;x<128;x++)if(__builtin_popcount(x)==3){idx[x]=k;M[k++]=x;}
    for(int q=1;q<=4;q++)for(int i=0;i<35;i++)for(int j=0;j<35;j++){
        int r=__builtin_popcount(M[i]&M[j]);if(max(0,3-q)<=r&&r<=4-q)compat[q][i]|=U(1)<<j;
    }
    for(int e=0;e<30;e++)for(int j=0;j<2;j++){
        int v=E[e][j],d=g[v]++;nb[v][d]=E[e][1-j];ed[v][d]=e;
    }
    p[0]=p[1]=4;p[2]=1;walk(1,14,2);
    for(int i=0;i<=20;i++)if(raw[i])cout<<"CENSUS "<<i<<" "<<raw[i]<<" "<<eligible[i]<<" "<<failed[i]<<endl;
    for(int i=136;i<=140;i++)cout<<"eligible score "<<i<<" count "<<scorehist[i]<<endl;
}
'''.replace('EDGES',init(E)).replace('TRI',init(tri)).replace(
    'SCORES',init(score)).replace('CYCLES',init(cycles))
with tempfile.TemporaryDirectory() as td:
    s=Path(td)/'s.cpp';exe=Path(td)/'s'
    s.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(s),"-o",str(exe)],check=True)
    res=subprocess.run([str(exe)],capture_output=True,text=True,check=True,timeout=240)
print(res.stdout,flush=True)
rows=[list(map(int,l.split()[1:])) for l in res.stdout.splitlines() if l.startswith('CENSUS ')]
assert dict((u,n) for u,n,_,_ in rows)==dict(raw)
print("total residual eligible, unscaled failures",sum(e for _,_,e,_ in rows),sum(f for *_,f in rows))

ex=next(l for l in res.stdout.splitlines() if l.startswith("EXAMPLE ")).split()
p=list(map(int,ex[1]));sets=list(map(int,ex[5:]))
assert len(sets)==15 and all(a.bit_count()==3 for a in sets)
H=nx.Graph();n=15
for (u,v),q in zip(E,p):
    r=(sets[u]&sets[v]).bit_count()
    assert max(0,3-q)<=r<=4-q
    for d in (2*q,9-2*q):
        nx.add_path(H,[u,*range(n,n+d-1),v]);n+=d-1
double=nx.Graph()
for u,v in H.edges:
    double.add_edges_from([((u,0),(v,1)),((u,1),(v,0))])
print("example expanded n,m,planar,oddg",len(H),len(H.edges),nx.check_planarity(H)[0],
      min(nx.shortest_path_length(double,(i,0),(i,1)) for i in range(15)))
# A nonzero bounded objective attaining equality: c[0]=-1, all other
# coefficients zero. Its upper overlap bound is zero on this fixed unit edge.
u,v=E[0]
B=max(-((x>>u)&(x>>v)&1) for x in range(32768))
print("nonzero equality example: b=0, c[0]=-1 only; B,L,L-7B",B,p[0]-4,p[0]-4-7*B)
```
