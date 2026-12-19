```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import lcm
import itertools
import shutil
import subprocess
import tempfile
from pathlib import Path

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Generate spherical triangulations, then dualize those of minimum degree 4.
# Completeness: a minimum-degree vertex z has degree 3, 4 or 5. The chords
# outside its link polygon are noncrossing, so some link vertex x meets no
# chord (triangulate the polygon and take an ear). Contract zx. The inverse
# splits x, transferring 0, 1 or 2 consecutive neighbors to z and sharing
# the neighbors immediately before and after that block.
source = r'''
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
struct Map { int n; vector<vector<int>> r; };
string rooted(const Map& g,int x,int y,int sign) {
    int id[16], parent[16], queue[16],tail=1;
    fill(id,id+16,-1); id[x]=0; parent[x]=y; queue[0]=x;
    string s;
    for(int h=0;h<tail;h++){
        int v=queue[h], d=g.r[v].size();
        int j=find(g.r[v].begin(),g.r[v].end(),parent[v])-g.r[v].begin();
        s+=char(d);
        for(int k=0;k<d;k++,j=(j+d+sign)%d){
            int w=g.r[v][j];
            if(id[w]<0){ id[w]=tail; queue[tail++]=w; parent[w]=v; }
            s+=char(id[w]);
        }
    }
    return s;
}
string canon(const Map& g){
    array<int,4> best={999,0,0,0};
    int a[16],b[16];
    for(int x=0;x<g.n;x++) a[x]=g.r[x].size();
    for(int x=0;x<g.n;x++){
        b[x]=0;
        for(int y:g.r[x]) b[x]+=a[y]*a[y]*a[y];
    }
    for(int x=0;x<g.n;x++)for(int y:g.r[x])
        best=min(best,array<int,4>{a[x],b[x],a[y],b[y]});
    string key;
    for(int x=0;x<g.n;x++)for(int y:g.r[x])
        if(array<int,4>{a[x],b[x],a[y],b[y]}==best)for(int e:{-1,1}){
            string s=rooted(g,x,y,e);
            if(key.empty()||s<key)key=s;
        }
    return key;
}
void dual(const Map& g){
    int f[16][16]; for(auto& row:f)fill(row,row+16,-1);
    int nf=0;
    for(int i=0;i<g.n;i++)for(int j:g.r[i])if(f[i][j]<0){
        int x=i,y=j,sz=0;
        do{
            if(f[x][y]>=0)abort();
            f[x][y]=nf; sz++;
            const auto& r=g.r[y];
            int t=(find(r.begin(),r.end(),x)-r.begin()+1)%r.size();
            x=y; y=r[t];
        }while(x!=i||y!=j);
        if(sz!=3)abort();
        nf++;
    }
    if(nf!=2*g.n-4)abort();
    cout<<nf;
    for(int x=0;x<g.n;x++)for(int y:g.r[x])if(x<y)
        cout<<' '<<f[x][y]<<' '<<f[y][x];
    cout<<'\n';
}
int main(){
    const int N=14;
    vector<Map> level={{4,{{1,2,3},{0,3,2},{0,1,3},{0,2,1}}}};
    for(int n=4;n<=N;n++){
        vector<Map> next; set<string> seen;
        for(const Map& g:level){
            int d[16],n3=0;
            for(int i=0;i<n;i++){d[i]=g.r[i].size();n3+=(d[i]==3);}
            if(n3==0)dual(g);
            if(n==N)continue;
            for(int x=0;x<n;x++)for(int j=0;j<d[x];j++)
              for(int k=0;k<=2 && k<=d[x]-2;k++){
                const auto& r=g.r[x];
                int p=r[j],q=r[(j+k+1)%d[x]],dx=d[x]-k+1,dz=k+3;
                if(dx<dz)continue; // new vertex is a minimum-degree vertex
                if(k==0 && (p<x||q<x))continue; // face insertion only once
                int deg3=n3-(d[x]==3)-(d[p]==3)-(d[q]==3)+(dx==3)+(dz==3);
                // One later split can eliminate at most two degree-3 vertices:
                // if x itself has degree 3, a degree-3 child remains.
                if(deg3>2*(N-n-1))continue;
                bool ok=true;
                for(int v=0;v<n;v++)if(v!=x && d[v]+(v==p||v==q)<dz){ok=false;break;}
                if(!ok)continue;
                Map h=g; h.n=n+1; h.r.emplace_back();
                h.r[x]={p,n}; h.r[n]={p};
                for(int t=1;t<=k;t++){
                    int v=r[(j+t)%d[x]];
                    h.r[n].push_back(v);
                    *find(h.r[v].begin(),h.r[v].end(),x)=n;
                }
                h.r[n].push_back(q); h.r[n].push_back(x);
                for(int t=k+1;t<d[x];t++)h.r[x].push_back(r[(j+t)%d[x]]);
                h.r[p].insert(find(h.r[p].begin(),h.r[p].end(),x),n);
                h.r[q].insert(find(h.r[q].begin(),h.r[q].end(),x)+1,n);
                if(seen.insert(canon(h)).second)next.push_back(move(h));
            }
        }
        level.swap(next);
    }
}
'''
compiler = next((p for c in ("c++","g++","clang++") if (p:=shutil.which(c))),None)
if not compiler:
    raise RuntimeError("No local C++ compiler; use a pure-Python triangulation generator next turn.")
with tempfile.TemporaryDirectory() as td:
    src,exe = Path(td)/"enumerate.cpp",Path(td)/"enumerate"
    src.write_text(source)
    subprocess.run([compiler,"-O2","-std=c++17",str(src),"-o",str(exe)],check=True)
    data = subprocess.check_output([str(exe)],timeout=120,text=True).splitlines()

graphs = {}
for line in data:
    n,*uv = map(int,line.split())
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(zip(uv[::2],uv[1::2]))
    assert len(uv)==3*n and set(dict(G.degree()).values())=={3}
    assert not any(nx.triangles(G).values())
    graphs.setdefault(n,[]).append(G)
print("Independent census:",{n:len(v) for n,v in graphs.items()},flush=True)
assert len(graphs[22])==525 and len(graphs[24])==2472

def alpha(G):
    adj = [sum(1<<j for j in G[i]) for i in range(len(G))]
    @lru_cache(None)
    def f(s):
        if not s:
            return 0
        b=s&-s
        return max(f(s^b),1+f((s^b)&~adj[b.bit_length()-1]))
    a=f((1<<len(G))-1)
    f.cache_clear()
    return a

core = nx.Graph()
for i in range(6):
    core.add_edges_from([(i,(i+1)%6),(6+i,6+(i+1)%6),(i,12+2*i),(6+i,13+2*i)])
core.add_edges_from((12+i,12+(i+1)%12) for i in range(12))
tight = [G for G in graphs[24] if alpha(G)==9]
assert len(tight)==1 and nx.is_isomorphic(tight[0],core)
print("Unique order-24 alpha=9 graph independently recovered.",flush=True)

def integerize(v):
    f = [Fraction(float(t)).limit_denominator(10**7) for t in v]
    d = lcm(*(x.denominator for x in f))
    return [int(x*d) for x in f],d

def exact_chi(G):
    I = list(nx.find_cliques(nx.complement(G)))
    M = np.zeros((len(G),len(I)),dtype=np.int8)
    for j,S in enumerate(I):
        M[S,j]=1
    r = linprog(np.ones(len(I)),A_ub=-M,b_ub=-np.ones(len(G)),method="highs-ds")
    assert r.success
    supp = np.flatnonzero(r.x)
    x,d = integerize(r.x[supp])
    assert min(x)>=0
    cover = [0]*len(G)
    for j,h in zip(supp,x):
        for v in I[j]:
            cover[v]+=h
    assert min(cover)>=d
    q=Fraction(sum(x),d)
    w,_=integerize(-r.ineqlin.marginals)
    assert min(w)>=0 and sum(w)>0
    A=max(sum(w[v] for v in S) for S in I)
    assert q==Fraction(sum(w),A)
    return q

# The previous turn certified extension for *every* law on the four matched
# exterior terminals. Hence one certificate on an intact exterior suffices
# simultaneously for all its edge deletions, all matchings and all core types.
total=0
for n,gs in sorted(graphs.items()):
    if n>22:
        continue
    hist=Counter(exact_chi(G) for G in gs)
    q=max(hist)
    assert q<=Fraction(8,3)
    joins=len(gs)*(3*n//2)*3*8
    total+=joins
    print("Exterior order",n,"graphs",len(gs),"exact max chi_f",q,
          "attainers",hist[q],"joins before exterior-edge/matching symmetries",joins,
          flush=True)
print("Certified smaller-exterior joins before symmetries:",total,flush=True)
```
