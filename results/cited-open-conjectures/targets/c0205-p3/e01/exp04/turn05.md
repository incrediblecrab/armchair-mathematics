```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess
import networkx as nx

# Direct check of intact connectivity and all seven single-occurrence
# deletions, without transfer matrices, for the one-critical-arc base
# from turn 1. Exhaust every P at lengths 2, 3, 4.
R, C = range(4), range(4,8)
missing = {(0,1),(0,2),(1,0),(4,5),(5,4),(6,4)}
H = [(0,5),(0,6),(0,7),(1,4),(1,5),(2,4),(3,4)]
A = sorted(({(u,v) for part in (R,C) for u in part for v in part if u!=v}
            - missing) | set(H) | {(4,0),(5,1),(6,2)})
assert len(A)==28

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
struct Arc {int u,v;};
U flood(const U*g,U start,U allowed,U target,int tail=-1,U erased=0){
    U r=start,f=start;
    while(f && !(r&target)){
        U a=0;
        for(;f;f&=f-1){
            int i=__builtin_ctzll(f);
            a|=i==tail?(g[i]&~erased):g[i];
        }
        f=a&allowed&~r;r|=f;
    }
    return r;
}
int main(){
    vector<Arc>a(28);for(auto&e:a)cin>>e.u>>e.v;
    array<int,7>h;for(int&i:h)cin>>i;
    for(int L:{2,3,4}){
        int n=8*L;U all=(U(1)<<n)-1;
        vector<U>cuts{0};
        for(int i=0;i<n;i++){
            cuts.push_back(U(1)<<i);
            for(int j=0;j<i;j++)cuts.push_back((U(1)<<i)|(U(1)<<j));
        }
        int hist[8]{},bad=0,best=-1;unsigned bestp=0;
        for(unsigned p=15;p<(1u<<28);){
            unsigned low=p&-p,z=p+low,next=z|(((p^z)>>2)/low);
            U o[32]{},in[32]{};int dst[28];
            for(int e=0;e<28;e++){
                int d=(p>>e)&1;dst[e]=8*d+a[e].v;
                for(int l=0;l<L;l++){
                    int u=8*l+a[e].u,v=8*((l+d)%L)+a[e].v;
                    o[u]|=U(1)<<v;in[v]|=U(1)<<u;
                }
            }
            bool strong=true;
            for(U s:cuts){
                U allowed=all^s,root=allowed&-allowed;
                if(flood(o,root,allowed,0)!=allowed || flood(in,root,allowed,0)!=allowed){
                    strong=false;break;
                }
            }
            if(!strong)++bad;
            else{
                int crit=0;
                for(int e:h){
                    int u=a[e].u;U start=U(1)<<u,target=U(1)<<dst[e];
                    for(U s:cuts)if(!(s&(start|target)) &&
                        !(flood(o,start,all^s,target,u,target)&target)){++crit;break;}
                }
                ++hist[crit];
                if(crit>best){best=crit;bestp=p;}
            }
            p=next;
        }
        cout<<"L "<<L<<" cuts "<<cuts.size()<<" not_strong "<<bad<<" strong_by_critical_count";
        int total=bad;for(int v:hist){cout<<' '<<v;total+=v;}assert(total==20475);
        cout<<" best "<<best<<" Pmask "<<bestp<<'\n';
    }
}
'''
with TemporaryDirectory(prefix="lift-direct-") as tmp:
    w=Path(tmp)
    (w/"check.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(w/"check.cpp"),"-o",str(w/"check")],check=True)
    data="\n".join(f"{u} {v}" for u,v in A)+"\n"+" ".join(str(A.index(e)) for e in H)
    out=subprocess.check_output([str(w/"check")],input=data,text=True)
print(out,end="")
rows=[s.split() for s in out.splitlines()]
row=max(rows,key=lambda a:(int(a[-3]),-int(a[1])))
L,pm=int(row[1]),int(row[-1])
P={e for j,e in enumerate(A) if pm>>j&1}
G=nx.DiGraph()
for i in range(L):
    G.add_edges_from((8*i+u,8*((i+((u,v) in P))%L)+v) for u,v in A)
V=list(range(8*L))
cuts=[S for k in range(3) for S in combinations(V,k)]
def failures(g):
    return [s for s in cuts if not nx.is_strongly_connected(g.subgraph(set(V)-set(s)))]
assert not failures(G)
print("Best direct-check representative (not a counterexample): L",L,"P",sorted(P),
      "intact strong for all",len(cuts),"sets; degrees (in,out)",
      sorted({(G.in_degree(v),G.out_degree(v)) for v in V}))
for u,v in H:
    x,y=u,v+8*((u,v) in P)
    F=G.copy()
    F.remove_edge(x,y)
    fail=failures(F)
    if fail:
        S=fail[0]
        assert x not in S and y not in S and not nx.has_path(F.subgraph(set(V)-set(S)),x,y)
        print((u,v),"critical; failing sets",len(fail),"first separator",S)
    else:
        paths=list(nx.node_disjoint_paths(F,x,y,cutoff=3))
        assert len(paths)==3 and len(set().union(*(set(p[1:-1]) for p in paths)))==sum(len(p)-2 for p in paths)
        print((u,v),"redundant; failing sets 0; three bypasses",paths)
```
