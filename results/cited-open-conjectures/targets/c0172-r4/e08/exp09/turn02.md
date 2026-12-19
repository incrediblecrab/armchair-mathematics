```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx

G = nx.from_graph6_bytes(b"QhfBKWFAWD`B?bA@b?GCFK_Nw??")
G.remove_node(4)
rim = [0,7,9,11,13,14,3,17]
inner = [5,8,10,12,15,16,2,1]
def triangles(R,I,c):
    return [tuple(sorted(f)) for i in range(8) for f in
            [(R[i],R[(i+1)%8],I[i]), (R[i],I[i-1],I[i]),
             (c,I[i-1],I[i])]]
def edges(F):
    return {tuple(sorted(e)) for f in F for e in combinations(f,2)}
assert edges(triangles(rim,inner,6)) == {tuple(sorted(e)) for e in G.edges}
# Rotation and reflection of each half independently reduce all 128
# identifications of each kind to the identity representative.
for j in range(8):
    for d in (-1,1):
        p = {rim[i]:rim[(j+d*i)%8] for i in range(8)}
        p.update({inner[i]:inner[(j+d*i-(d<0))%8] for i in range(8)})
        p[6] = 6
        assert all(G.has_edge(p[u],p[v]) for u,v in G.edges)
print("All 16 rim symmetries extend; one representative per join type.", flush=True)

R = list(range(8))
F = triangles(R,list(range(8,16)),16) + triangles(R,list(range(17,25)),25)
E = edges(F) - {(0,1)}
F = [f for f in F if not {0,1} <= set(f)]
assert len(E)==71 and len(F)==46 and edges(F)==E
N = [{b if a==v else a for a,b in E if v in (a,b)} for v in range(26)]
assert min(map(len,N)) >= 3

# Independent whole-core computation: each requirement is "at least three
# colors on S". For colors in F_2^2 this is equivalent to all three nonzero
# binary projections being nonconstant on S. Pin vertex 0 to (0,0).
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using i128=__int128_t;
void write128(i128 v) { if(v>=10)write128(v/10); cout<<int(v%10); }
int main(){
    int n,m;
    while(cin>>n>>m){
        vector<uint32_t> masks(m);
        for(auto& k:masks) cin>>k;
        const int L=1<<(n-1);
        vector<int32_t> f(L);
        int size=0;
        for(int x=0;x<L;x++){
            uint32_t z=uint32_t(x)<<1;
            bool ok=true;
            for(auto k:masks){
                uint32_t a=z&k;
                if(!a || a==k){ok=false;break;}
            }
            size+=(f[x]=ok);
        }
        for(int h=1;h<L;h*=2)
            for(int j=0;j<L;j+=2*h)
                for(int i=j;i<j+h;i++){
                    int a=f[i],b=f[i+h];
                    f[i]=a+b;f[i+h]=a-b;
                }
        i128 s=0;
        for(i128 a:f) s+=a*a*a;
        if(s<0 || s%L) return 2;
        cout<<"|B|="<<size<<" pinned=";write128(s/L);cout<<endl;
    }
}
'''
jobs = []
for name, protected in [("unmarked",set(range(26))),("all-marked",set()),
                        ("protect cut endpoints",{0,1}),("universal",None)]:
    marked = F if protected is None else [f for f in F if not protected.intersection(f)]
    untouched = set(range(26)) - {v for f in marked for v in f}
    tested = set(range(26)) if protected is None else untouched
    groups = {frozenset(s) for s in [*marked, *(N[v] for v in tested)]}
    minimal = sorted((s for s in groups if not any(t<s for t in groups)),
                     key=lambda s:(len(s),sorted(s)))
    masks = [sum(1<<v for v in s) for s in minimal]
    jobs.append(f"26 {len(masks)}\n"+" ".join(map(str,masks))+"\n")
    print(name,"marks",len(marked),"tested",sorted(tested),flush=True)
with TemporaryDirectory() as td:
    src = Path(td)/"xor.cpp"
    exe = Path(td)/"xor"
    src.write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input="".join(jobs),text=True,check=True)
```
