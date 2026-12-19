```python
# Reconstruct further order-44 census candidates offline. A two-edge switch
# is only a way to find graphs: membership and colorability are tested afresh.
import ctypes as ct
import itertools
import os
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx
import numpy as np
from pysat.solvers import Glucose4

seeds = """kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W
kgAQpW??G?_????H?Ao?U?G??A???K??C??H??A???G???QA??E???J????????@G???C?G???????????@G????U????Ao???@??????O?????@C?????_????@G?????O?????@??????AO?G????o?????@W
kgAQpY?GG??@?HA?????Q?@W?Ao?????C?O@C?????????Q???U???J????????@???_C???G?????????@G????U????Ao???@??????O?????@?A????_????@G?????O?????@??????AO?@????o?????@W
kgAQpW??G?_????H?Ao?U?G??A???H??C??H??A???G???QC??E???JO???????@A????????G????g??????G???????AO????J?????U????C???????_???C?G?G?????????O??????AO?????Ao?????@W
kgAQpY?A??_@?H?G?A??Q??W?Ao?????C_?????G??C_????@?????H???Ao???UC????????G??A?G???????G??????AO????J?????U???O????????_??O??G???G???????O??????AO?????Ao?????@W
khc?@GUAo??@_???_@G??@???AO?Ao?@W??????G?G?_??????????H???Ao???UO????????G??@?G???C?A????????AO????J?????U?@??????????_@????G??_??????@????????AO?????Ao?????@W
k`S?@GUAq??@_@???_??Q?@W?Ao?????E??????G??C_???G??????H???Ao???U?_???????G??A?G??????@???????AO????J?????U???O????????_??O??G???G???????O??????AO?????Ao?????@W""".splitlines()
expected = [{4:584},{4:560},{4:588},{4:552},{4:560,6:4},{4:589,6:2},{4:550,6:5}]
work = Path(tempfile.mkdtemp(prefix="switch44-"))
U = ct.c_uint64
arr = U * 44
histtype = ct.c_int * 45

csrc = r"""
#include <stdint.h>
#include <string.h>
typedef uint64_t U;
#define FULL (((U)1<<44)-1)
#define BIT(i) ((U)1<<(i))
#define IDX(x) __builtin_ctzll(x)
static U adj[44], mate[44];
static int *hist;
static int visit(U rem) {
    if (!rem) {
        U unseen=FULL;
        int odd=0;
        while (unseen) {
            U curr=unseen & -unseen, prev=0;
            int parity=0;
            while (curr & unseen) {
                int v=IDX(curr);
                unseen ^= curr; parity ^= 1;
                U opts=adj[v] & ~mate[v] & ~prev;
                prev=curr; curr=opts & -opts;
            }
            odd+=parity;
        }
        if (odd<4) return 0;
        ++hist[odd]; return 1;
    }
    U bestv=0,besto=0;
    int best=4;
    for (U r=rem;r;r&=r-1) {
        U v=r&-r, o=adj[IDX(v)]&rem;
        int k=__builtin_popcountll(o);
        if (!k) return 1;
        if (k<best) { best=k; bestv=v; besto=o; if (k==1) break; }
    }
    while (besto) {
        U u=besto&-besto; besto-=u;
        mate[IDX(u)]=bestv; mate[IDX(bestv)]=u;
        if (!visit(rem ^ u ^ bestv)) return 0;
    }
    return 1;
}
int evaluate(const U *input, int *out) {
    memcpy(adj,input,sizeof(adj));
    memset(out,0,45*sizeof(int)); hist=out;
    /* A triangle has a cyclic cut of size at most three in a
       connected cubic graph of order 44. */
    for (int i=0;i<44;++i)
        for (U r=adj[i];r;r&=r-1)
            if (adj[i]&adj[IDX(r)]) return 0;
    return visit(FULL) && hist[4]>0;
}
"""
cc = next((shutil.which(x) for x in ("cc","gcc","clang") if shutil.which(x)),None)
lib = None
if cc:
    src = work/"odd.c"
    src.write_text(csrc)
    so = work/("odd.dylib" if sys.platform=="darwin" else "odd.so")
    proc = subprocess.run([cc,"-O3","-std=c99","-fPIC",
                           "-dynamiclib" if sys.platform=="darwin" else "-shared",
                           str(src),"-o",str(so)],capture_output=True,text=True)
    if proc.returncode:
        print("Native accelerator unavailable:",proc.stderr[:500])
    else:
        lib = ct.CDLL(str(so))
        lib.evaluate.argtypes = [ct.POINTER(U),ct.POINTER(ct.c_int)]
        lib.evaluate.restype = ct.c_int
print("Perfect-matching enumerator:", "native" if lib else "Python", flush=True)

def evaluate(a):
    if lib:
        h=histtype()
        if lib.evaluate(a,h): return {i:x for i,x in enumerate(h) if x}
        return None
    if any(a[u]&a[v] for u in range(44) for v in range(u) if (a[u]>>v)&1):
        return None
    full=(1<<44)-1; mate=[0]*44; h=Counter()
    def visit(r):
        if not r:
            todo=full; odd=0
            while todo:
                cur=todo&-todo; prev=0; parity=0
                while todo&cur:
                    todo^=cur; parity^=1; v=cur.bit_length()-1
                    o=a[v]&~mate[v]&~prev
                    prev,cur=cur,o&-o
                odd+=parity
            if odd<4: return False
            h[odd]+=1
            return True
        t=r; best=4
        while t:
            b=t&-t; t-=b; o=a[b.bit_length()-1]&r; k=o.bit_count()
            if k==0: return True
            if k<best:
                v,q,best=b,o,k
                if k==1: break
        while q:
            b=q&-q; q-=b
            mate[v.bit_length()-1]=b; mate[b.bit_length()-1]=v
            if not visit(r^v^b): return False
        return True
    return dict(h) if visit(full) and h[4] else None

def es(g):
    return sorted(tuple(sorted(e)) for e in g.edges())

def adjbits(g):
    return arr(*(sum(1<<u for u in g[v]) for v in range(44)))

def cyclic4(g):
    if not nx.is_connected(g): return False
    ee=es(g); ix={e:i for i,e in enumerate(ee)}
    t=nx.bfs_tree(g,0).to_undirected()
    s=[0]*len(ee)
    for k,(u,v) in enumerate(e for e in ee if not t.has_edge(*e)):
        p=nx.shortest_path(t,u,v)
        for e in [(u,v)]+[tuple(sorted(e)) for e in zip(p,p[1:])]:
            s[ix[e]] |= 1<<k
    # In a cubic graph a tree shore of a bond of size <=3 can only
    # be a singleton, and then the three cut edges form its star.
    if 0 in s or len(set(s))!=len(s): return False
    lookup={x:i for i,x in enumerate(s)}
    for i,j in itertools.combinations(range(len(ee)),2):
        k=lookup.get(s[i]^s[j],-1)
        if k>j and not (set(ee[i])&set(ee[j])&set(ee[k])): return False
    return True

def key(g):
    a=nx.to_numpy_array(g,nodelist=range(44),dtype=np.int64)
    w=a; cols=[]
    for _ in range(9):
        z=w@a
        cols.extend(((w*w).sum(1),(w*z).sum(1)))
        w=z
    rows=[r.tobytes() for r in np.column_stack(cols)]
    nx.set_node_attributes(g,dict(enumerate(rows)),"sig")
    return tuple(sorted(rows))

def packing(g):
    ee=es(g); ix={e:i for i,e in enumerate(ee)}
    line=nx.relabel_nodes(nx.line_graph(g),lambda e:tuple(sorted(e)))
    F=[]
    for i,e in enumerate(ee):
        v=6*i+1
        F.append(list(range(v,v+6)))
        F.extend([-v-c,-v-d] for c,d in itertools.combinations(range(6),2))
        for f,d in sorted(nx.single_source_shortest_path_length(line,e,cutoff=2).items()):
            j=ix[f]
            if j>i: F.extend([-v-c,-6*j-1-c] for c in range(0 if d==1 else 2,6))
    with Glucose4(bootstrap_with=F,with_proof=True) as sol:
        if not sol.solve():
            (work/"candidate.edges").write_text(repr(ee))
            (work/"candidate.cnf").write_text(f"p cnf {6*len(ee)} {len(F)}\n"+
                "".join(" ".join(map(str,c))+" 0\n" for c in F))
            (work/"candidate.drat").write_text("\n".join(sol.get_proof())+"\n")
            raise RuntimeError(f"Unverified UNSAT; graph edges={ee}; proof in {work}")
        model=set(sol.get_model())
    digits=[]
    for i in range(len(ee)):
        c,=[c for c in range(6) if 6*i+1+c in model]
        digits.append(c)
    for c in range(6):
        group=[e for e,d in zip(ee,digits) if c==d]
        vs={v for e in group for v in e}
        assert len(vs)==2*len(group)
        if c>=2: assert g.subgraph(vs).number_of_edges()==len(group)
    return "".join(map(str,digits))

graphs=[]; buckets=defaultdict(list)
def register(g,h):
    bucket=buckets[(tuple(sorted(h.items())),key(g))]
    for j in bucket:
        b=graphs[j]
        if hasattr(nx,"vf2pp_is_isomorphic"):
            same=nx.vf2pp_is_isomorphic(g,b,node_label="sig")
        else:
            same=nx.is_isomorphic(g,b,node_match=lambda a,b:a["sig"]==b["sig"])
        if same: return False
    bucket.append(len(graphs)); graphs.append(g)
    return True

for i,s in enumerate(seeds):
    g=nx.from_graph6_bytes(s.encode())
    h=evaluate(adjbits(g))
    assert h==expected[i] and cyclic4(g) and register(g,h)
    print("Seed",i,"SAT",packing(g),flush=True)

deadline=time.monotonic()+240
parent=0; counts=Counter(); paused=None
while parent<len(graphs) and not paused:
    g=graphs[parent]; a=adjbits(g); ee=es(g)
    for rank,((u,v),(x,y)) in enumerate(itertools.combinations(ee,2)):
        if rank%32==0 and time.monotonic()>deadline:
            paused=(parent,rank); break
        if len({u,v,x,y})!=4: continue
        for p,q in ((x,y),(y,x)):
            if (a[u]>>p)&1 or (a[v]>>q)&1: continue
            counts["simple switches"]+=1
            flips=((u,(1<<v)^(1<<p)),(v,(1<<u)^(1<<q)),
                   (p,(1<<q)^(1<<u)),(q,(1<<p)^(1<<v)))
            for t,mask in flips: a[t]^=mask
            h=evaluate(a)
            for t,mask in flips: a[t]^=mask
            if not h: continue
            counts["triangle-free oddness 4"]+=1
            b=g.copy()
            b.remove_edges_from([(u,v),(p,q)])
            b.add_edges_from([(u,p),(v,q)])
            if not cyclic4(b): continue
            counts["also cyclically 4-edge-connected"]+=1
            if register(b,h):
                idx=len(graphs)-1
                cert=packing(b)
                print("NEW",idx,"parent",parent,"delete",(u,v),(p,q),
                      "add",(u,p),(v,q),"2-factor hist",h,"SAT",cert,flush=True)
    if not paused:
        parent+=1
        print("Completed parent",parent-1,"classes so far",len(graphs),flush=True)
print("Distinct order-44 cyclically 4-edge-connected oddness-four SAT classes:",len(graphs))
print("Switch counts:",dict(counts),"frontier:",paused,"closed:",parent==len(graphs))
```
