```python
import itertools as it
import subprocess
import tempfile
import time
from pathlib import Path
from collections import Counter

import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

# Measure the minimum extension count on the core with the most U-orbits
# requiring nonproper colorings at each exhaustively searched order.
peaks = [
    ("O|fIID`Kww_p?`?a_RG?]", 13, 777),
    ("P|tIJC`KGba@CPCOb?G]B?R_", 5, 1623),
    ("Q|eKKE@_M?gBTD[?b_OKC?kcB_G", 7, 3161),
]

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using M=uint32_t; using H=uint64_t;
int n; M all,N[24]{},E[24]{},cl[4]{};
int ix(M a){return __builtin_ctz(a);}
int pc(M a){return __builtin_popcount(a);}
M bit(int i){return M(1)<<i;}
int divs(M m){return int(bool(m&cl[0]))+bool(m&cl[1])+bool(m&cl[2])+bool(m&cl[3]);}
vector<M> F,ds;
void clique(M f){for(M t=f;t;t&=t-1)E[ix(t)]|=f^(t&-t);}
int score[24];
H countpart(M free,M u,H cap){
    for(M t=u;t;t&=t-1){
        M nb=N[ix(t)];int open=pc(nb&free);
        if(open<3 && divs(nb)+open<3)return 0;
    }
    if(!free)return 1;
    int best=-1,v=-1;
    for(M t=free;t;t&=t-1){
        int w=ix(t),z=divs(E[w]);if(z==4)return 0;
        int s=128*z+score[w];if(s>best){best=s;v=w;}
    }
    H ans=0;
    for(M &c:cl)if(!(c&E[v])){
        bool fresh=!c;c|=bit(v);
        ans+=countpart(free^bit(v),u,cap-ans);
        c^=bit(v);
        if(ans==cap||fresh)break;
    }
    return ans;
}
void proper(M free){
    if(!free){
        M d=0;for(int v=0;v<n;v++)if(divs(N[v])<3)d|=bit(v);
        for(M e:ds)if((e&d)==e)return;
        ds.erase(remove_if(ds.begin(),ds.end(),[&](M e){return (d&e)==d;}),ds.end());
        ds.push_back(d);return;
    }
    int v=-1,best=-1;
    for(M t=free;t;t&=t-1){
        int x=ix(t),s=32*divs(N[x])+pc(N[x]);
        if(s>best){best=s;v=x;}
    }
    for(M &c:cl)if(!(N[v]&c)){
        bool fresh=!c;c|=bit(v);proper(free^bit(v));c^=bit(v);if(fresh)break;
    }
}
int main(){
    int nf,k;cin>>n>>nf>>k;all=bit(n)-1;
    for(int i=0;i<n;i++)cin>>N[i];F.resize(nf);for(M &f:F)cin>>f;
    proper(all);assert(!ds.empty()&&ds.front()!=0);
    H best[2]{ULLONG_MAX-1,ULLONG_MAX-1},ties[2]{},number[2]{};
    M witness[2]{};
    for(int j=0;j<k;j++){
        M u;cin>>u;int hard=1;
        for(M d:ds)if(!(d&u)){hard=0;break;}
        number[hard]++;fill(E,E+n,0);
        for(M f:F)if(!(f&u))clique(f);
        for(M t=u;t;t&=t-1){M nb=N[ix(t)];if(pc(nb)==3)clique(nb);}
        for(int i=0;i<n;i++)score[i]=4*pc(E[i])+pc(N[i]&u);
        H c=countpart(all,u,best[hard]+1);
        assert(c>0);
        if(c<best[hard]){best[hard]=c;ties[hard]=0;witness[hard]=u;}
        if(c==best[hard])ties[hard]++;
    }
    for(int h=0;h<2;h++)
        cout<<h<<" "<<number[h]<<" "<<best[h]<<" "<<ties[h]<<" "<<witness[h]<<"\n";
}
'''

def prepare(s, d):
    P = nx.from_graph6_bytes(s.encode())
    planar, emb = nx.check_planarity(P)
    assert planar and nx.node_connectivity(P) >= 4
    directed = set()
    pf = [tuple(emb.traverse_face(a,b,directed)) for a in emb for b in emb[a]
          if (a,b) not in directed]
    assert all(len(f) == 3 for f in pf)
    labels = sorted(set(P) - {d})
    ren = {v:i for i,v in enumerate(labels)}
    G = nx.relabel_nodes(P.subgraph(labels),ren,copy=True)
    faces = sorted(tuple(sorted(ren[v] for v in f)) for f in pf if d not in f)
    n = len(G)
    nb = [sum(1<<w for w in G[v]) for v in range(n)]
    fm = [sum(1<<w for w in f) for f in faces]
    u = np.arange(1<<n,dtype=np.uint32)
    full = (1<<n)-1
    touched = np.zeros_like(u)
    for f in fm:
        touched[(u & f) == 0] |= f
    u = u[(touched | u) == full]
    path = np.zeros(len(u),dtype=bool)
    for v,N in enumerate(nb):
        z = N & u
        path |= ((u & (1<<v)) != 0) & ((z & (z-1)) != 0)
    u = u[path]
    for p in nx.isomorphism.GraphMatcher(P,P).isomorphisms_iter():
        if p[d] != d:
            continue
        im = np.zeros_like(u)
        for i,v in enumerate(labels):
            im |= ((u >> i) & 1) << ren[p[v]]
        u = u[u <= im]
    marked = np.zeros(len(u),dtype=np.int16)
    for f in fm:
        marked += (u & f) == 0
    u = u[np.lexsort((u,-marked))]
    return labels,G,faces,nb,fm,u

def independent_count(G,faces,u,labels):
    marked = [f for f in faces if not any(u & (1<<v) for v in f)]
    n = len(G)
    U = [v for v in range(n) if u & (1<<v)]
    assert marked
    def x(v,k): return 4*v+k+1
    pairs = list(it.combinations(range(4),2))
    cnf = []
    for v in range(n):
        cnf.append([x(v,k) for k in range(4)])
        cnf.extend([[-x(v,a),-x(v,b)] for a,b in pairs])
    for f in marked:
        for a,b in it.combinations(f,2):
            for k in range(4):
                cnf.append([-x(a,k),-x(b,k)])
    for v in U:
        assert G.degree(v) >= 3
        for a,b in pairs:
            cnf.append([x(w,k) for w in G[v] for k in (a,b)])
    # Pin a rainbow face: exactly one representative per color-permutation orbit.
    cnf.extend([[x(v,k)] for k,v in enumerate(marked[0])])
    core = expanded = 0
    with Minisat22(bootstrap_with=cnf) as sat:
        while sat.solve():
            pos = {p for p in sat.get_model() if p>0}
            c = [next(k for k in range(4) if x(v,k) in pos) for v in range(n)]
            sat.add_clause([-x(v,k) for v,k in enumerate(c)])
            core += 1
            if core == 1:
                H = G.copy()
                cc = c.copy()
                for f in marked:
                    H.add_edges_from((len(cc),v) for v in f)
                    cc.append(next(iter(set(range(4))-{c[v] for v in f})))
                hist = Counter(len({cc[w] for w in H[v]}) for v in H)
                assert all(len({cc[w] for w in H[v]})>=min(3,H.degree(v)) for v in H)
                example = ("".join(map(str,c)), sorted(hist.items()))
            # A deficient touched corner has exactly two original neighbor colors.
            # Its failure event restricts every incident center to that pair.
            old = [sum(1<<k for k in {c[w] for w in G[v]}) for v in range(n)]
            D = [v for v in range(n) if old[v].bit_count()<3]
            assert all(v not in U and old[v].bit_count()==2 for v in D)
            ways = 0
            for mask in range(1<<len(D)):
                allowed = [15]*len(marked)
                for j,v in enumerate(D):
                    if mask & (1<<j):
                        for i,f in enumerate(marked):
                            if v in f:
                                allowed[i] &= old[v]
                term = 1
                for a in allowed:
                    term *= a.bit_count()
                ways += (-1 if mask.bit_count()%2 else 1)*term
            assert ways>0
            expanded += ways
    return (len(marked), core, 24*expanded, example)

with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"count.cpp").write_text(src)
    subprocess.run(["g++","-O3","-mpopcnt","-std=c++17","count.cpp","-o","count"],cwd=p,check=True)
    for s,d,expected_hard in peaks:
        t=time.monotonic()
        labels,G,faces,nb,fm,us=prepare(s,d)
        data = (f"{len(G)} {len(faces)} {len(us)}\n"+" ".join(map(str,nb))+"\n"
                +" ".join(map(str,fm))+"\n"+" ".join(map(str,us))+"\n")
        r=subprocess.run(["./count"],cwd=p,input=data,capture_output=True,text=True,check=True,timeout=140)
        print("PARENT",s,"delete",d,"U orbits",len(us),flush=True)
        for line in r.stdout.splitlines():
            h,total,base,ties,u=map(int,line.split())
            assert not h or total==expected_hard
            U=[v for i,v in enumerate(labels) if (u>>i)&1]
            print("proper core extension",not h,"orbits",total,
                  "minimum labeled extendable core colorings",24*base,
                  "attaining orbits",ties,"example U parent labels",U,flush=True)
            m,count,expanded,example=independent_count(G,faces,u,labels)
            assert count==base
            print("pinned SAT count",count,"marked faces",m,
                  "labeled original-graph colorings",expanded,
                  "example core colors (increasing surviving labels), expanded diversity histogram",example,
                  flush=True)
        print("seconds",round(time.monotonic()-t,2),flush=True)
```
