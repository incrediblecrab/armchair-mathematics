```python
from base64 import b85decode
from zlib import decompress
from collections import Counter
from ctypes import CDLL, POINTER, c_int, c_uint64
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
import subprocess
import networkx as nx
from pysat.solvers import Glucose4

# The unrestricted test already succeeded on every switch. For the census
# seeds and the triple-damage example, distinguish actual minimum |D| from
# the arbitrary |D| returned by SAT, using a second algorithm.
blobs = [
'c-qaC%MyYx3`O_;)FpJB;<%_Yen1^vI3xeRw}qmVhtv?NUGQkra7dHfx_r>t!jBRM92J>D<2{aWvu+8d0-}|$$Blb<aC`mL_SRKw>3o^iX=m+x7Qw2y`!85(w`kmUbs`@@h>yPHqY>XFbNs4c@hN`Aix1h)H@q*LuX2%>&p&9X{8P?@mgiHM>VwOdTE7J9I0t;!A>S!;{fgAbhJ0!DK@0h(e$@X`^KaAs>?ezv{Nw0{n&yK{{IFlEA1nA0^dsV9=!cy<UrhEFC7>UCeY5@i!~gNE@6Qu_ruiui%j6TyzY$-Ye;oY~tzVJ)*pP1_ejNSC*#B7iA<Y--N009bV~=5Z',
'c-p0ru?~Yk2!{8*6d*R#IM7SFqjBiaq3^#HxYM&!hh8F)Uk<(>UmMgTpsWnYpoXeUFoN+C9{{5u0$HoBlH@BrJ&Yy9RHJ4k53D5%__)4b%{ExC&yxrB=bm)~^n=^w^(S967Hbn8Ax_B`v-wV)uU?|0#G2J+*I#^i<id{SwqbE|LSpEA3$zAo4XfIR8Cr7e65k%u@SNI%x)(f+Y5UX6ChwiT*;0Og^SK?`Q}!OkA)&+`Q3a(~j^0bw_LruP2@-Qk@M$PFwm!iQGCFx0a(fhuU6U7Mbz|i{@m=`?|GlT6',
'c-p;@F$;r042Adpsh4YnLmX0}dn^te9Q^-VlbnY_K`B^o2uXZ-es`G|<zxs8gBYSD!U+wO2mb(a0SS<FQI}SZG`%e}y*HEBu6cRJ(uaWSK&m5QLnZH83+9bS=<Zk#jkih9<clAl%QybShXX#Rxt_0xb@%<mDx#hJ%4YO0?}snG;(HBWFtTBpEe0FTDJvP@fW^QUM|C|`cc_IfZ%MO-FziD3OzT|=J7lxplDF22d$UG+-tv6_1kC&5'
]
cpp = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
using U=uint64_t;
inline U B(int i){return U(1)<<i;}
inline int bit(U s){return __builtin_ctzll(s);}
inline int size(U s){return __builtin_popcountll(s);}
struct T {
    int n,best;
    U all,nb[63]{},okC[63]{},okD[63]{},bc,bd,total=0,freeC=0;
    U oddcycle(U alive){
        int p[63],d[63],q[63];
        U seen=0;
        for(U left=alive;left;left=alive&~seen){
            int root=bit(left),tail=1;q[0]=root;
            seen|=B(root);p[root]=root;d[root]=0;
            for(int i=0;i<tail;++i){
                int u=q[i];
                for(U z=nb[u]&alive;z;z&=z-1){
                    int v=bit(z);
                    if(!(seen&B(v))){
                        seen|=B(v);p[v]=u;d[v]=1+d[u];q[tail++]=v;
                    }else if((d[u]&1)==(d[v]&1)){
                        int a=u,b=v;U cycle=0;
                        while(a!=b){
                            if(d[a]<d[b])std::swap(a,b);
                            cycle|=B(a);a=p[a];
                        }
                        cycle|=B(a);assert(size(cycle)%2==1);
                        return cycle;
                    }
                }
            }
        }
        return 0;
    }
    void hit(U c,U d,U alive,U allowed,U cycle){
        if(!cycle){
            if(size(d)<best){best=size(d);bc=c;bd=d;}
            return;
        }
        if(size(d)+1>=best)return;
        for(U z=cycle&allowed;z;z&=z-1){
            int v=bit(z);U rest=alive&~B(v);
            hit(c,d|B(v),rest,allowed&okD[v],oddcycle(rest));
            if(size(d)+1>=best)return;
        }
    }
    void maximal(U c,U P,U X){
        if(!P){
            if(X)return;
            ++total;U rest=all^c,cy=oddcycle(rest);
            if(!cy)++freeC;
            hit(c,0,rest,rest,cy);
            return;
        }
        int pivot=-1,score=-1;
        for(U z=P|X;z;z&=z-1){
            int u=bit(z),h=size(P&okC[u]);
            if(h>score){pivot=u;score=h;}
        }
        for(U z=P&~okC[pivot];z;z&=z-1){
            int u=bit(z);
            maximal(c|B(u),P&okC[u],X&okC[u]);
            P^=B(u);X|=B(u);
        }
    }
};
extern "C" void opt(int n,const U* nb,U* ans){
    T t;t.n=n;t.all=B(n)-1;t.bc=ans[0];t.bd=ans[1];t.best=size(t.bd);
    std::copy(nb,nb+n,t.nb);
    for(int u=0;u<n;++u){
        U reach=B(u);
        for(int i=1;i<=3;++i){
            U z=reach;
            for(;z;z&=z-1)reach|=nb[bit(z)];
            if(i==2)t.okC[u]=t.all^reach;
            if(i==3)t.okD[u]=t.all^reach;
        }
    }
    t.maximal(0,t.all,0);
    ans[0]=t.bc;ans[1]=t.bd;ans[2]=t.total;ans[3]=t.freeC;
}
'''
def full_sat(g):
    F=[];R=(1,1,2,3)
    for u in g:
        X=[4*u+i+1 for i in range(4)]
        F.append(X)
        F.extend([-a,-b] for a,b in combinations(X,2))
        d=nx.single_source_shortest_path_length(g,u,cutoff=3)
        for v in d:
            if v>u:
                F.extend([-X[i],-(4*v+i+1)] for i,r in enumerate(R) if d[v]<=r)
    with Glucose4(bootstrap_with=F) as s:
        assert s.solve()
        m=set(s.get_model())
    cl=[[i for i in range(4) if 4*u+i+1 in m] for u in range(len(g))]
    assert all(len(a)==1 for a in cl)
    w="".join("ABCD"[a[0]] for a in cl)
    for u,v in combinations(range(len(g)),2):
        if w[u]==w[v]:
            assert nx.shortest_path_length(g,u,v)>R["ABCD".index(w[u])]
    assert nx.is_bipartite(g.subgraph([u for u in g if w[u] in "AB"]))
    return w

seeds=[nx.from_graph6_bytes(line) for b in blobs for line in decompress(b85decode(b)).splitlines()]
assert len(seeds)==31
h=seeds[0].copy()
h.remove_edges_from([(9,11),(25,27)])
h.add_edges_from([(9,25),(11,27)])
graphs=seeds+[h]
hist=Counter()
with TemporaryDirectory() as td:
    p=Path(td);(p/"opt.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(p/"opt.cpp"),"-o",str(p/"opt.so")],check=True)
    lib=CDLL(str(p/"opt.so"))
    lib.opt.argtypes=[c_int,POINTER(c_uint64),POINTER(c_uint64)]
    lib.opt.restype=None
    for i,g in enumerate(graphs):
        n=len(g);w=full_sat(g)
        nb=(c_uint64*n)(*(sum(1<<v for v in g[u]) for u in range(n)))
        ans=(c_uint64*4)(*(sum(1<<u for u in range(n) if w[u]==ch) for ch in "CD"),0,0)
        lib.opt(n,nb,ans)
        C,D=({u for u in range(n) if mask>>u&1} for mask in ans[:2])
        low=g.subgraph(set(g)-C-D)
        side=nx.algorithms.bipartite.color(low)
        word="".join("C" if u in C else "D" if u in D else "AB"[side[u]] for u in range(n))
        distances=dict(nx.all_pairs_shortest_path_length(g))
        mins=[min((distances[u][v] for u,v in combinations([u for u in g if word[u]==ch],2)),default=None)
              for ch in "ABCD"]
        assert not C&D and all(x is None or x>r for x,r in zip(mins,(1,1,2,3)))
        assert nx.is_bipartite(low) and ((ans[3]>0)==(len(D)==0))
        if i<31:hist[len(D)]+=1
        print("seed" if i<31 else "triple-damage switch",i,"min |D|",len(D),
              "maximal C",ans[2],"maximal C with bipartite complement",ans[3],flush=True)
        if i==31:
            print("SWITCH CERTIFICATE",nx.to_graph6_bytes(g,header=False).strip().decode(),
                  "C",sorted(C),"D",sorted(D),"word",word,"minimum within-class distances",mins)
print("SEED MINIMUM |D| HISTOGRAM",dict(sorted(hist.items())))
# Completeness: enlarge any feasible C to a maximal 2-packing in G, moving
# newly covered D vertices into C. This cannot increase |D| or introduce a
# residual odd cycle. For each maximal C, every feasible D must hit the
# exhibited residual odd cycle, so branching on its eligible vertices is exact.
```
