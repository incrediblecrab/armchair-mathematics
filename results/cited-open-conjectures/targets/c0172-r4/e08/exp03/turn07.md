```python
from collections import Counter
from itertools import combinations
from pathlib import Path
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

# Recover the exact exceptional protected sets as Boolean intervals, so the
# final record determines the tuple set for every path AND every S.
A = b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G"
C = b"M|eKMD_OXDF@Bb?}?"
pats = [(0,1,0,1),(0,1,0,2),(0,1,2,1)]
cases = {
    A: [(0,(9,8,7,6),1),(9,(12,16,8,0),2),(9,(16,8,0,10),0),
        (16,(6,17,8,9),2),(16,(17,8,9,12),0),(16,(8,9,12,15),0),
        (16,(9,12,15,6),1)],
    C: [(0,(2,1,7,6),0),(2,(10,8,1,0),0),(6,(0,7,13,10),0),
        (10,(2,11,12,6),0),(10,(6,13,8,2),0)]
}
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def cover(truth,n):
    X=np.arange(1<<n,dtype=np.uint32)
    rel=sum(1<<i for i in range(n) if np.any(truth != truth[X^(1<<i)]))
    groups={rel:set(int(v)&rel for v in np.flatnonzero(truth))}
    primes=[]
    while groups:
        nxt={}
        for mask,vals in groups.items():
            used=set()
            for i in range(n):
                b=1<<i
                if not mask&b:continue
                joined={v for v in vals if not v&b and v|b in vals}
                if joined:
                    nxt.setdefault(mask^b,set()).update(joined)
                    used.update(joined);used.update(v|b for v in joined)
            primes.extend((v,mask^v) for v in vals-used)
        groups=nxt
    stamps=[(pack((X&(a|b))==a),a,b) for a,b in primes]
    left=pack(truth);ans=[]
    while left:
        _,a,b,st=max(((left&st).bit_count(),-a,-b,st) for st,a,b in stamps)
        assert left&st and not st&~pack(truth)
        left &= ~st
        ans.append((-a,-b))
    return sorted(ans)

for code,rows in cases.items():
    G=nx.from_graph6_bytes(code);_,E=nx.check_planarity(G);seen=set()
    faces=[tuple(E.traverse_face(u,v,seen)) for u in G for v in E[u] if (u,v) not in seen]
    print("parent",code.decode(),flush=True)
    for h,path,k in rows:
        V=sorted(set(G)-{h});n=len(V);X=np.arange(1<<n,dtype=np.uint32)
        F=[tuple(V.index(v) for v in f) for f in faces if h not in f]
        N=[[V.index(w) for w in G[v] if w!=h] for v in V]
        p=[V.index(v) for v in path]
        def x(v,j):return 1+4*v+j
        def labels(m):return sum(1<<v for i,v in enumerate(V) if m>>i&1)
        pins=[x(v,j) for v,j in zip(p,pats[k])]
        active={};tests={};untouched=[np.ones(len(X),dtype=bool) for _ in V]
        with Minisat22() as sat:
            for v in range(n):
                sat.add_clause([x(v,i) for i in range(4)])
                for i,j in combinations(range(4),2):sat.add_clause([-x(v,i),-x(v,j)])
            for f in F:
                g=4*n+1+len(active)
                mark=(X&sum(1<<i for i in f))==0
                active[g]=pack(mark);tests[g]=(f,3)
                for v in f:untouched[v] &= ~mark
                for a,b in combinations(f,2):
                    for j in range(4):sat.add_clause([-g,-x(a,j),-x(b,j)])
            for v in set(range(n))-set(p):
                g=4*n+1+len(active)
                active[g]=pack(untouched[v]);need=min(3,len(N[v]));tests[g]=(N[v],need)
                for bad in combinations(range(4),need-1):
                    sat.add_clause([-g]+[x(w,j) for w in N[v] for j in range(4) if j not in bad])
            allX=(1<<len(X))-1;todo=allX;lose=0
            while todo:
                i=todo.bit_length()-1
                aa=pins+[g for g in active if active[g]>>i&1]
                stamp=allX
                if sat.solve(assumptions=aa):
                    model=set(sat.get_model())
                    c=[next(j for j in range(4) if x(v,j) in model) for v in range(n)]
                    for g,(nb,q) in tests.items():
                        if len({c[w] for w in nb})<q:stamp &= ~active[g]
                else:
                    for g in sat.get_core():
                        if g in active:stamp &= active[g]
                    lose |= stamp
                assert stamp>>i&1
                todo &= ~stamp
        truth=np.unpackbits(np.frombuffer(lose.to_bytes(len(X)//8,"little"),dtype=np.uint8),
                            bitorder="little").astype(bool)
        intervals=cover(truth,n)
        replay=np.zeros(len(X),dtype=bool)
        for a,b in intervals:replay |= (X&(a|b))==a
        assert np.array_equal(replay,truth)
        print(h,path,"lost",''.join(map(str,pats[k])),"S count",int(truth.sum()),
              "hex (required in S, forbidden in S)",
              [(format(labels(a),'x'),format(labels(b),'x')) for a,b in intervals],flush=True)

# Independently verify the sharp 36-tuple example on the first named parent.
G=nx.from_graph6_bytes(A);_,E=nx.check_planarity(G);seen=set()
H=G.copy();h=0;p=(9,8,7,6);H.remove_node(h)
F=sorted(tuple(sorted(f)) for u in G for v in E[u] if (u,v) not in seen
         for f in [E.traverse_face(u,v,seen)] if h not in f)
V=sorted(H);N={v:set(H[v]) for v in V}
assert len(F)==22 and not H.has_edge(p[0],p[3])
def proper_maps(pat):
    c=dict(zip(p,pat))
    def visit():
        if len(c)==len(V):
            yield dict(c)
            return
        _,_,v,opts=min((len(o),-len(N[v]),v,o) for v in V if v not in c
                       for o in [sorted(set(range(4))-{c[w] for w in N[v] if w in c})])
        for j in opts:
            c[v]=j
            yield from visit()
            del c[v]
    yield from visit()
maps=[list(proper_maps(pat)) for pat in pats]
print("sharp primary pinned counts",list(map(len,maps)))
c=maps[0][0]
H.add_edge(p[3],p[0])
for i,f in enumerate(F,18):
    H.add_edges_from((i,v) for v in f)
    c[i],=set(range(4))-{c[v] for v in f}
hub=18+len(F)
H.add_edges_from((hub,v) for v in p)
c[hub]=2
for i in range(4):
    f=(p[i],p[(i+1)%4],hub);z=hub+i+1
    H.add_edges_from((z,v) for v in f)
    c[z],=set(range(4))-{c[v] for v in f}
assert all(len({c[w] for w in H[v]})>=min(3,H.degree(v)) for v in H)
print("sharp primary full witness: core in increasing label order",''.join(str(c[v]) for v in V),
      "hub color",c[hub],"all centers missing fourth color",
      "order",len(H),"edges",H.number_of_edges(),
      "open-neighborhood histogram",sorted(Counter(len({c[w] for w in H[v]}) for v in H).items()))

# Only remove the specifically named files of the earlier private compile job,
# if that run's temporary directory is present in this interpreter.
root=Path("/tmp/pocket-count-epn8osz9")
names=["count.cpp","count","results",*(f"0-{h}.in" for h in [0,1,3,5,6,9,12,16]),
       "1-4.in","1-6.in"]
if (root.is_dir() and not root.is_symlink() and set(q.name for q in root.iterdir())==set(names)
        and all((root/name).is_file() and not (root/name).is_symlink() for name in names)
        and "struct DD{" in (root/"count.cpp").read_text()):
    for name in names:(root/name).unlink()
    root.rmdir()
```
