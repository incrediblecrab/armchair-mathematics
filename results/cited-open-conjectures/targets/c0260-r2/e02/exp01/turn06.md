```python
# Reconstruct missing census candidates by changing exactly three edges,
# allowing incident deleted edges. Test oddness and cyclic connectivity
# before admitting a graph as a new source for the four-cut experiment.
import ctypes as C
import sys, subprocess, shutil, tempfile, time, zlib, base64
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx
import numpy as np
from pysat.solvers import Glucose4

base = """kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W
kgAQpW??G?_????H?Ao?U?G??A???K??C??H??A???G???QA??E???J????????@G???C?G???????????@G????U????Ao???@??????O?????@C?????_????@G?????O?????@??????AO?G????o?????@W
kgAQpY?GG??@?HA?????Q?@W?Ao?????C?O@C?????????Q???U???J????????@???_C???G?????????@G????U????Ao???@?????@?A????_????@G?????O?????@??????AO?@????o?????@W
kgAQpW??G?_????H?Ao?U?G??A???H??C??H??A???G???QC??E???JO???????@A????????G????g??????G???????AO????J?????U????C???????_???C?G?G?????????O??????AO?????Ao?????@W
kgAQpY?A??_@?H?G?A??Q??W?Ao?????C_?????G??C_????@?????H???Ao???UC????????G??A?G???????G??????AO????J?????U???O????????_??O??G???G???????O??????AO?????Ao?????@W
khc?@GUAo??@_???_@G??@???AO?Ao?@W??????G?G?_??????????H???Ao???UO????????G??@?G???C?A????????AO????J?????U?@??????????_@????G??_??????@????????AO?????Ao?????@W
k`S?@GUAq??@_@???_??Q?@W?Ao?????E??????G??C_???G??????H???Ao???U?_???????G??A?G??????@???????AO????J?????U???O????????_??O??G???G???????O??????AO?????Ao?????@W""".splitlines()
base[2] = "kgAQpY?GG??@?HA?????Q?@W?Ao?????C?O@C?????????Q???U???J????????@???_C???G?????????@G????U????Ao???@??????O?????@?A????_????@G?????O?????@??????AO?@????o?????@W"
initial = [nx.from_graph6_bytes(s.encode()) for s in base]
for p,u,v,x,y in [(0,0,10,18,19),(1,2,28,36,37),(1,2,28,39,42),
                   (2,4,6,18,28),(2,8,9,18,28),(2,18,28,36,37),
                   (3,4,28,27,26),(3,4,28,42,39),(4,2,20,11,10),
                   (4,2,20,16,13),(5,0,1,30,20),(5,5,8,30,20),
                   (6,0,1,2,24),(6,2,24,13,16)]:
    g=initial[p].copy()
    g.remove_edge(u,v); g.remove_edge(x,y); g.add_edges_from([(u,x),(v,y)])
    initial.append(g)

src = r"""
#include <stdint.h>
#include <string.h>
typedef uint64_t U;
typedef uint32_t W;
#define BT(x) ((U)1<<(x))
#define IDX(x) __builtin_ctzll(x)
#define FULL (BT(44)-1)
static U orig[44],a[44],mate[44];
static int e[66][2],h[45];
static U checked,hit;
typedef void (*emit)(const U*,const int*);

static int match(U r) {
    if (!r) {
        U unseen=FULL; int odd=0;
        while (unseen) {
            U curr=unseen&-unseen,prev=0; int parity=0;
            while (curr&unseen) {
                int v=IDX(curr);
                unseen^=curr; parity^=1;
                U q=a[v]&~mate[v]&~prev; prev=curr; curr=q&-q;
            }
            odd+=parity;
        }
        if (odd<4) return 0;
        ++h[odd]; return 1;
    }
    U bv=0,bq=0; int best=4;
    for (U z=r;z;z&=z-1) {
        U v=z&-z,q=a[IDX(v)]&r; int d=__builtin_popcountll(q);
        if (!d) return 1;
        if (d<best) { best=d; bv=v; bq=q; if(d==1) break; }
    }
    while(bq) {
        U u=bq&-bq; bq-=u;
        mate[IDX(u)]=bv; mate[IDX(bv)]=u;
        if (!match(r^bv^u)) return 0;
    }
    return 1;
}
static int slot(W x,const W *table) {
    unsigned i=(x*2654435761U)>>24;
    while (table[i] && table[i]!=x) i=(i+1)&255;
    return i;
}
static int cyclic4(void) {
    int par[44],queue[44],n=1;
    for(int i=0;i<44;++i) par[i]=-2;
    par[0]=-1; queue[0]=0;
    for(int i=0;i<n;++i) {
        int u=queue[i];
        for(U r=a[u];r;r&=r-1) {
            int v=IDX(r);
            if(par[v]==-2) { par[v]=u; queue[n++]=v; }
        }
    }
    if(n!=44) return 0;
    W diff[44]={0},s[66],tab[256]={0};
    U ends[66],by[256];
    int k=0;
    for(int u=0;u<44;++u) for(U r=a[u];r;r&=r-1) {
        int v=IDX(r);
        if(v<=u || par[u]==v || par[v]==u) continue;
        W x=1U<<k;
        diff[u]^=x; diff[v]^=x;
        ends[k]=BT(u)|BT(v); s[k++]=x;
    }
    for(int i=43;i>0;--i) {
        int u=queue[i],v=par[u]; W x=diff[u];
        diff[v]^=x; ends[k]=BT(u)|BT(v); s[k++]=x;
    }
    if(k!=66) return 0;
    for(int i=0;i<66;++i) {
        if(!s[i]) return 0;
        int j=slot(s[i],tab);
        if(tab[j]) return 0;
        tab[j]=s[i]; by[j]=ends[i];
    }
    for(int i=0;i<66;++i) for(int j=0;j<i;++j) {
        W x=s[i]^s[j]; int p=slot(x,tab);
        if(tab[p] && !(ends[i]&ends[j]&by[p])) return 0;
    }
    return 1;
}
int init(const U *b) {
    memcpy(a,b,sizeof(a)); memcpy(orig,b,sizeof(a));
    int k=0;
    for(int i=0;i<44;++i) {
        if(__builtin_popcountll(a[i])!=3) return 0;
        for(U r=a[i];r;r&=r-1) {
            int j=IDX(r);
            if(a[i]&a[j]) return 0;
            if(j>i) { e[k][0]=i; e[k++][1]=j; }
        }
    }
    memset(h,0,sizeof(h));
    return k==66 && cyclic4() && match(FULL) && h[4];
}
static void flip(int u,int v) { a[u]^=BT(v); a[v]^=BT(u); }
void scan(int i,int mode,emit send) {
    for(int j=i+1;j<66;++j) for(int k=(mode==3?j+1:66);k<(mode==3?66:67);++k) {
        int idx[3]={i,j,k};
        for(int t=0;t<mode;++t) flip(e[idx[t]][0],e[idx[t]][1]);
        int lim=mode==3?8:2;
        for(int m=0;m<lim;++m) {
            int u[3],v[3],ok=1;
            for(int t=0;t<mode;++t) {
                int nt=(t+1)%mode;
                u[t]=e[idx[t]][(m>>t)&1];
                v[t]=e[idx[nt]][1^((m>>nt)&1)];
                if(u[t]==v[t] || (orig[u[t]]&BT(v[t]))) { ok=0;break; }
                for(int l=0;l<t;++l)
                    if((u[t]==u[l] && v[t]==v[l]) || (u[t]==v[l] && v[t]==u[l])) ok=0;
                if(!ok) break;
            }
            if(!ok) continue;
            ++checked;
            for(int t=0;t<mode;++t) flip(u[t],v[t]);
            for(int t=0;t<mode;++t) if(a[u[t]]&a[v[t]]) ok=0;
            if(ok) {
                memset(h,0,sizeof(h));
                if(match(FULL) && h[4] && cyclic4()) { ++hit; send(a,h); }
            }
            for(int t=0;t<mode;++t) flip(u[t],v[t]);
        }
        for(int t=0;t<mode;++t) flip(e[idx[t]][0],e[idx[t]][1]);
    }
}
U num(int what) { return what?hit:checked; }
"""
out=Path(tempfile.mkdtemp(prefix="recover44-"))
(out/"rec.c").write_text(src)
cc=next(shutil.which(x) for x in ("cc","gcc","clang") if shutil.which(x))
so=out/("rec.dylib" if sys.platform=="darwin" else "rec.so")
subprocess.run([cc,"-O3","-std=c99","-fPIC","-dynamiclib" if sys.platform=="darwin" else "-shared",
                str(out/"rec.c"),"-o",str(so)],check=True)
lib=C.CDLL(str(so)); U=C.c_uint64; A=U*44
CB=C.CFUNCTYPE(None,C.POINTER(U),C.POINTER(C.c_int))
lib.init.argtypes=[C.POINTER(U)]
lib.scan.argtypes=[C.c_int,C.c_int,CB]; lib.scan.restype=None
lib.num.argtypes=[C.c_int]; lib.num.restype=U
def bits(g):
    return A(*(sum(1<<u for u in g[v]) for v in range(44)))
def g6(g):
    return nx.to_graph6_bytes(g,header=False).strip().decode()
def packing(g):
    es=sorted(tuple(sorted(e)) for e in g.edges())
    line=nx.relabel_nodes(nx.line_graph(g),lambda e:tuple(sorted(e)))
    ix={e:i for i,e in enumerate(es)}; F=[]
    for i,e in enumerate(es):
        z=6*i+1; F.append(list(range(z,z+6)))
        F.extend([-z-c,-z-d] for c,d in combinations(range(6),2))
        for f,d in sorted(nx.single_source_shortest_path_length(line,e,cutoff=2).items()):
            j=ix[f]
            if j>i: F.extend([-z-c,-6*j-1-c] for c in range(0 if d==1 else 2,6))
    with Glucose4(bootstrap_with=F,with_proof=True) as solver:
        if not solver.solve():
            (out/"negative.edges").write_text(repr(es))
            (out/"negative.cnf").write_text(f"p cnf 396 {len(F)}\n"+
                "".join(" ".join(map(str,c))+" 0\n" for c in F))
            (out/"negative.drat").write_text("\n".join(solver.get_proof())+"\n")
            raise RuntimeError(f"Unverified UNSAT; graph6={g6(g)} edges={es}, artifacts={out}")
        m=set(solver.get_model())
    digits=[]
    for i in range(66):
        c,=[c for c in range(6) if 6*i+c+1 in m]
        digits.append(c)
    for c in range(6):
        group=[e for e,d in zip(es,digits) if c==d]; vs={v for e in group for v in e}
        assert len(vs)==2*len(group)
        if c>=2: assert g.subgraph(vs).number_of_edges()==len(group)
    return "".join(map(str,digits))

graphs=[]; buckets=defaultdict(list)
def register(g):
    a=nx.to_numpy_array(g,nodelist=range(44),dtype=np.int64)
    w=a; cols=[]
    for _ in range(8):
        z=w@a; cols.extend(((w*w).sum(1),(w*z).sum(1))); w=z
    rows=[r.tobytes() for r in np.column_stack(cols)]
    nx.set_node_attributes(g,dict(enumerate(rows)),"sig")
    bucket=buckets[tuple(sorted(rows))]
    for j in bucket:
        b=graphs[j]
        if hasattr(nx,"vf2pp_is_isomorphic"):
            same=nx.vf2pp_is_isomorphic(g,b,node_label="sig")
        else: same=nx.is_isomorphic(g,b,node_match=lambda a,b:a["sig"]==b["sig"])
        if same: return False
    bucket.append(len(graphs)); graphs.append(g); return True

for g in initial: assert lib.init(bits(g)) and register(g)
pending=[]
@CB
def gather(a,h):
    pending.append((tuple(a[:44]),tuple((i,h[i]) for i in range(45) if h[i])))

deadline=time.monotonic()+240
parent=0; paused=None
while parent<len(graphs) and not paused:
    assert lib.init(bits(graphs[parent]))
    for mode in ([3] if parent<21 else [2,3]):
        for i in range(66-mode+1):
            if time.monotonic()>deadline:
                paused=(parent,mode,i); break
            lib.scan(i,mode,gather)
            for adj,hist in pending:
                g=nx.Graph()
                g.add_nodes_from(range(44))
                g.add_edges_from((v,u) for v,row in enumerate(adj)
                                 for u in range(v+1,44) if row>>u&1)
                if register(g):
                    cert=packing(g)
                    print("NEW",len(graphs)-1,"from",parent,"mode",mode,
                          "hist",hist,g6(g),cert,flush=True)
            pending.clear()
        if paused: break
    if not paused:
        parent+=1
        print("Completed",parent,"parents;",len(graphs),"qualified classes",flush=True)
print("Eligible moves tested",lib.num(0),"qualifying labeled hits",lib.num(1),
      "distinct sources",len(graphs),"resume",paused)
print("All source graph6, newline-separated zlib+base64:",
      base64.b64encode(zlib.compress("\n".join(map(g6,graphs)).encode(),9)).decode())
```
