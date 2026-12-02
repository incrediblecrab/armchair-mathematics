```python
from pathlib import Path
import subprocess, sys
from collections import Counter
import networkx as nx

# Reconstruct the explicitly counted order-14 and order-16 kernel censuses
# in the log, including graphs with bridges so switches need not preserve
# bridgelessness. Generate all smaller even orders as well.
w = Path("four_odd_work")
w.mkdir(exist_ok=True)
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using E = pair<int,int>;
using Edges = vector<E>;
struct G {
    int n;
    int a[64][3]{};
    G(int n_,const Edges& es):n(n_) {
        int d[64]{};
        for(auto [u,v]:es) {
            assert(u!=v && d[u]<3 && d[v]<3);
            a[u][d[u]++]=v; a[v][d[v]++]=u;
        }
        for(int i=0;i<n;++i) {
            assert(d[i]==3);
            sort(a[i],a[i]+3);
            assert(a[i][0]!=a[i][1] && a[i][1]!=a[i][2]);
        }
    }
};
// Canonical key: minimum sequence of sorted neighbour triples over all
// roots and all orders of discovery of previously unseen neighbours.
struct Canon {
    const G& g;
    int id[64],inv[64];
    unsigned char cur[192]{},best[192];
    Canon(const G& g_):g(g_) {
        memset(best,255,sizeof(best));
        fill(id,id+g.n,-1);
        for(int root=0;root<g.n;++root) {
            id[root]=0; inv[0]=root;
            visit(0,1);
            id[root]=-1;
        }
    }
    void visit(int row,int seen) {
        if(row==g.n) {
            memcpy(best,cur,3*g.n);
            return;
        }
        assert(row<seen);
        int u=inv[row],fresh[3],nf=0;
        unsigned char t[3];
        int nt=0;
        for(int v:g.a[u]) {
            if(id[v]<0) fresh[nf++]=v;
            else t[nt++]=id[v];
        }
        sort(t,t+nt);
        for(int j=0;j<nf;++j) t[nt+j]=seen+j;
        memcpy(cur+3*row,t,3);
        // Recheck the whole prefix: a sibling can improve best.
        if(memcmp(cur,best,3*(row+1))>0) return;
        do {
            for(int j=0;j<nf;++j) { id[fresh[j]]=seen+j; inv[seen+j]=fresh[j]; }
            visit(row+1,seen+nf);
            for(int j=0;j<nf;++j) id[fresh[j]]=-1;
        } while(next_permutation(fresh,fresh+nf));
    }
    string key() const { return string((const char*)best,3*g.n); }
};
Edges unpack(const string& s) {
    Edges es;
    for(int u=0;u<int(s.size())/3;++u)
        for(int j=0;j<3;++j) if(u<(unsigned char)s[3*u+j])
            es.emplace_back(u,(unsigned char)s[3*u+j]);
    return es;
}
string graph6(int n,const Edges& e) {
    bool adj[64][64]{};
    for(auto [u,v]:e) adj[u][v]=adj[v][u]=true;
    string s(1,char(63+n));
    int acc=0,k=0;
    for(int v=1;v<n;++v) for(int u=0;u<v;++u) {
        acc=2*acc+adj[u][v];
        if(++k==6) { s+=char(63+acc); k=acc=0; }
    }
    if(k) s+=char(63+(acc<<(6-k)));
    return s;
}
Edges J(int s) {
    return {{s,s+1},{s,s+2},{s+1,s+2},{s+1,s+3},{s+2,s+3},
            {s,s+4},{s+3,s+4}};
}
int main(int argc,char** argv) {
    int N=stoi(argv[1]);
    assert(N<=18);
    map<int,set<string>> census;
    auto put=[&](int n,const Edges& es) {
        G g(n,es);
        census[n].insert(Canon(g).key());
    };
    put(4,{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}});
    for(int n=4;n<=N;n+=2) {
        if(n==10 || n==16) {
            // The only trees of pendant subdivided K4 lobes at these orders.
            Edges es;
            int k=(n+2)/6;
            for(int i=0;i<k;++i) {
                auto p=J(5*i);
                es.insert(es.end(),p.begin(),p.end());
            }
            if(k==2) es.emplace_back(4,9);
            else for(int i=0;i<3;++i) es.emplace_back(5*i+4,15);
            put(n,es);
        }
        ofstream out("four_odd_work/cubic"+to_string(n)+".g6");
        for(const auto& key:census[n]) {
            Edges es=unpack(key);
            out<<graph6(n,es)<<'\n';
            if(n+2<=N) for(int i=0;i<int(es.size());++i)
                for(int j=i+1;j<int(es.size());++j) {
                    auto [a,b]=es[i]; auto [c,d]=es[j];
                    Edges h=es;
                    h[i]={a,n}; h[j]={c,n+1};
                    h.emplace_back(b,n); h.emplace_back(d,n+1); h.emplace_back(n,n+1);
                    put(n+2,h);
                }
            if(n+4<=N) for(int i=0;i<int(es.size());++i) {
                auto [a,b]=es[i];
                Edges h=es;
                h[i]={a,n}; h.emplace_back(b,n+3);
                h.emplace_back(n,n+1); h.emplace_back(n,n+2);
                h.emplace_back(n+1,n+2); h.emplace_back(n+1,n+3); h.emplace_back(n+2,n+3);
                put(n+4,h);
            }
        }
        cout<<"generated "<<n<<" "<<census[n].size()<<endl;
    }
}
'''
(w/"cubic.cpp").write_text(cpp)
subprocess.run(["g++", "-std=c++17", "-O3", str(w/"cubic.cpp"), "-o", str(w/"cubic")],
               check=True)
subprocess.run([str(w/"cubic"), "16"], check=True, timeout=215)

# Completeness of the reductions used above:
# In a triangle-free region an edge on a cycle can be deleted and its
# endpoints suppressed. An edge of a triangle in no diamond also works.
# For a diamond with distinct outside neighbours x,y, contract the whole
# diamond link to xy if xy is absent; otherwise delete and smooth xy.
# A diamond with x=y is a pendant J. Unless one of the preceding reductions
# works, contracting the J lobes leaves a tree of degree-3 internal vertices
# and J leaves (K4 treated separately). With L leaves its order is 6L-2.
expected = [1, 2, 5, 19, 85, 509, 4060]
assert [len((w/f"cubic{n}.g6").read_bytes().splitlines()) for n in range(4,17,2)] == expected
print("Previous exact solver persisted:", (w/"exact.py").is_file())
if (w/"exact.py").is_file():
    sys.path.insert(0,str(w.resolve()))
    from exact import test
    for n in range(4,17,2):
        counts = Counter()
        for line in (w/f"cubic{n}.g6").read_bytes().splitlines():
            g = nx.from_graph6_bytes(line)
            counts["bridgeless" if not nx.has_bridges(g) else "bridged"] += 1
            r = test(g)
            if isinstance(r,str):
                counts["SAT_verified"] += 1
            else:
                print("REFUTATION", line.decode(), {k:v for k,v in r.items() if k!="proof"})
                (w/f"unsat_{n}_{counts['UNSAT']}.rup").write_text("\n".join(r["proof"])+"\n")
                counts["UNSAT"] += 1
                if not nx.is_isomorphic(g,nx.petersen_graph()):
                    print("NON-PETERSEN FAILURE",line.decode(),r)
                    raise SystemExit
        print(n,dict(counts),flush=True)
```
