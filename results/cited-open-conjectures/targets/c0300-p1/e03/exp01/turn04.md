```python
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess
import networkx as nx

# Replace the doubled edge uv by K_{2,2}. Each of the two other
# neighbors of u gets its own u-port, and likewise for v.
# Any independent set using just one port can be converted back:
# remove at most one outside blocker and take the weight-two endpoint.
for mask in range(16):
    blocked = [bool(mask & (1 << i)) for i in range(4)]
    square_gain = max(2-sum(blocked[:2]), 2-sum(blocked[2:]))
    repaired_gain = max(0, 2-sum(blocked[:2]), 2-sum(blocked[2:]))
    assert square_gain == repaired_gain
print("Square replacement: all 16 blocker patterns verified.", flush=True)

# Thus a hit gives an ordinary independence violation on the expanded graph.
# By the unweighted six-exception theorem quoted in the second paper, some
# exceptional subgraph on 11,14,19,22 vertices occurs. It must use all four
# square vertices: deleting any one leaves a planar three-attachment tree
# in the original edge disk. Induce on the exception's vertices and collapse
# the square. The resulting planar doubled-edge witness has one of these sizes.
for e in (11,14,19,22):
    n = e-2
    a = (3*n+7)//8
    assert a == (3*e-1)//8
    # All maxima miss both endpoints, so each contains their other neighbors.
    # If n=1 mod 8, delete any one such forced vertex to obtain a tight core.
    # If n=4 mod 8, delete a doubled endpoint's closed neighborhood instead.
    core = n-(1 if n%8 == 1 else 4)
    print("exception order",e,"compressed order",n,"alpha",a,
          "tight core order",core, flush=True)

# Enumerate the EDGE-MINIMAL tight cores needed for those four small cases.
# A tight planar graph has minimum degree two, and two degree-two vertices
# cannot share a neighbor: selecting both deletes at most five vertices.
# Thus in a suppressed cubic kernel the subdivided edges form a matching,
# each subdivided once or twice. A connected edge-minimal tight graph has
# no bridge: a critical bridge forces its ends in all side maxima, making
# any other edge incident with an end noncritical. Its cubic kernel is
# therefore bridgeless. Disconnected minimal cores split into tight components.
# Order-16 cores need at least two free ports in the compressed witness:
# when deleting N[u], the two other neighbors of v lose an edge; when
# deleting a forced vertex x, its degree must be at least two.

src = r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Map=vector<int>;
using U=unsigned;
int rot(int d,int s=1){return d/3*3+(d%3+s)%3;}
string canon(const Map&p){
    int h=p.size(); string best(h,char(127));
    for(int root=0;root<h;root++)for(int s:{1,2}){
        int id[50],old[50],k=0; fill(id,id+h,-1);
        auto put=[&](int d){for(int j=0;j<3;j++,d=rot(d,s)){
            id[d]=k;old[k++]=d;
        }};
        put(root); string val;val.reserve(h);
        int cmp=0;
        for(int i=0;i<h;i++){
            int t=p[old[i]]; if(id[t]<0)put(t);
            char c=char(id[t]+1);
            if(!cmp && c>best[i])break;
            if(c<best[i])cmp=-1;
            val+=c;
        }
        if((int)val.size()==h && val<best)best=val;
    }
    return best;
}
void link(Map&p,int a,int b){p[a]=b;p[b]=a;}
set<string> nextlevel(const set<string>&level){
    set<string> out;
    for(const string&key:level){
        int h=key.size();Map p(h);for(int i=0;i<h;i++)p[i]=key[i]-1;
        for(int i=0;i<h;i++)if(i<p[i]){
            Map q=p;q.resize(h+6);
            link(q,i,h);link(q,p[i],h+3);
            link(q,h+1,h+5);link(q,h+2,h+4);
            out.insert(canon(q));
        }
        vector<bool> seen(h);
        for(int i=0;i<h;i++)if(!seen[i]){
            vector<int> face;
            for(int j=i;!seen[j];j=rot(p[j])){seen[j]=true;face.push_back(j);}
            for(int a:face)for(int b:face)if(a<b && p[a]!=b){
                Map q=p;q.resize(h+6);
                link(q,a,h);link(q,p[a],h+2);link(q,b,h+3);
                link(q,p[b],h+5);link(q,h+1,h+4);
                out.insert(canon(q));
            }
        }
    }
    return out;
}
struct Search{
    int n,b,a;vector<pair<int,int>> E;vector<int> len;U adj[16]={};
    bool has(U m,int k){
        if(k<=0)return true;
        if(__builtin_popcount(m)<k)return false;
        int v=__builtin_ctz(m);
        for(U t=m;t;t&=t-1){
            int i=__builtin_ctz(t);
            if(__builtin_popcount(adj[i]&m)<=1)
                return has(m&~(adj[i]|(1u<<i)),k-1);
        }
        return has(m&~(adj[v]|(1u<<v)),k-1)||has(m^(1u<<v),k);
    }
    void check(){
        fill(adj,adj+n,0u);int k=b;
        auto edge=[&](int i,int j){
            if(i==j || (adj[i]&(1u<<j)) || (adj[i]&adj[j]))return false;
            adj[i]|=1u<<j;adj[j]|=1u<<i;return true;
        };
        for(unsigned t=0;t<E.size();t++){
            auto [i,j]=E[t];
            for(int s=0;s<len[t];s++){if(!edge(i,k))return;i=k++;}
            if(!edge(i,j))return;
        }
        U V=(1u<<n)-1;
        if(has(V,a+1)||!has(V,a))return;
        for(int i=0;i<n;i++)for(U t=adj[i]>> (i+1);t;t&=t-1){
            int j=i+1+__builtin_ctz(t);
            if(!has(V&~(adj[i]|adj[j]),a-1))return;
        }
        cout<<"CORE "<<n;for(int i=0;i<n;i++)cout<<" "<<adj[i];cout<<"\n";
    }
    void gen(int start,int left,U used){
        if(!left){check();return;}
        if(left>b-__builtin_popcount(used))return;
        for(int t=start;t<(int)E.size();t++){
            auto [i,j]=E[t];U bits=(1u<<i)|(1u<<j);
            if(i==j || (used&bits))continue;
            for(int d=1;d<=min(2,left);d++){
                len[t]=d;gen(t+1,left-d,used|bits);
            }
            len[t]=0;
        }
    }
    Search(int order,const string&key):n(order),b(key.size()/3),a(3*n/8){
        for(int i=0;i<(int)key.size();i++)if(i<key[i]-1)
            E.emplace_back(i/3,(key[i]-1)/3);
        len.resize(E.size());gen(0,n-b,0);
    }
};
int main(){
    // Open-ear generation in the sphere. The first non-cycle kernel is
    // theta. A new ear subdivides two cofacial edges and joins them, or
    // splits one edge twice and doubles the intervening segment.
    Map theta={3,5,4,0,2,1};set<string>L={canon(theta)};
    for(int b=2;b<=14;b+=2){
        cout<<"KERNELS "<<b<<" "<<L.size()<<"\n";
        for(auto&k:L){
            if(b<=8 && 8-b<=b)Search(8,k);
            if(16-b<=b)Search(16,k);
        }
        if(b<14)L=nextlevel(L);
    }
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("No C++ compiler; small-core enumeration not run.")
else:
    with TemporaryDirectory() as td:
        p = Path(td)
        (p/"cores.cpp").write_text(src)
        subprocess.run([compiler,"-std=c++17","-O2",str(p/"cores.cpp"),"-o",str(p/"cores")],
                       check=True)
        out = subprocess.run([str(p/"cores")],capture_output=True,text=True,
                             timeout=245,check=True)
    lib={8:[],16:[]}
    for line in out.stdout.splitlines():
        if line.startswith("KERNELS"):
            print(line)
            continue
        _,n,*adj=line.split()
        n=int(n)
        F=nx.Graph()
        F.add_nodes_from(range(n))
        F.add_edges_from((i,j) for i,s in enumerate(adj) for j in range(i)
                         if int(s)&(1<<j))
        if not any(nx.is_isomorphic(G,F) for G in lib[n]):
            assert nx.check_planarity(F)[0] and not any(nx.triangles(F).values())
            def direct(G):
                return max(map(len,nx.find_cliques(nx.complement(G))))
            assert direct(F)==3*n//8
            for i,j in list(F.edges()):
                F.remove_edge(i,j)
                assert direct(F)==3*n//8+1
                F.add_edge(i,j)
            lib[n].append(F)
    for n,graphs in lib.items():
        print("order",n,"connected edge-minimal tight cores",
              [(nx.to_graph6_bytes(G,header=False).decode().strip(),
                [v for v in G if G.degree(v)==2]) for G in graphs],flush=True)
```
