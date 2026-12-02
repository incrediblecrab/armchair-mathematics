```python
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

G = nx.Graph()
for i in range(5):
    u, l = 1+i, 6+i
    G.add_edges_from([(0,u), (11,l), (u,1+(i+1)%5), (l,6+(i+1)%5),
                      (u,l), (u,6+(i-1)%5)])
full = {tuple(p[i] for i in range(12))
        for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()}
def compose(p,q):
    return tuple(p[j] for j in q)
squares = {compose(p,p) for p in full}
rot = {tuple(range(12))}
todo = list(rot)
while todo:
    p = todo.pop()
    for q in squares:
        r = compose(p,q)
        if r not in rot:
            rot.add(r)
            todo.append(r)
assert (len(full),len(rot)) == (120,60)
# Squares preserve orientation; their subgroup already has the full rotation order.

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a ^= b

def experiment(name, group, seconds):
    start = monotonic()
    orbs, seen = [], set()
    for a in range(4096):
        if a not in seen:
            inds = tuple(bits(a))
            o = sorted({sum(1 << p[i] for i in inds) for p in group})
            assert not seen.intersection(o)
            seen.update(o)
            orbs.append(o)
    n = len(orbs)
    reps = [o[0] for o in orbs]
    w = list(map(len,orbs))
    six = [i for i,a in enumerate(reps) if a.bit_count()==6]
    assert (n,len(six)) == ((82,18) if name=="full" else (96,24))
    assert sum(w[i] for i in six)==924 and sum(w)==4096

    # Transitivity lets us fix the upper representative in the comparability test.
    edges = [(i,j) for i,o in enumerate(orbs) for j,b in enumerate(reps)
             if reps[i].bit_count()<b.bit_count() and any((a&b)==a for a in o)]
    rows = {}
    for j in six:
        s = reps[j]
        hits = {}
        for i,o in enumerate(orbs):
            for t in {a&s for a in o}:
                hits[t] = hits.get(t,0) | (1<<i)
        assert len(hits)==64
        rows[s] = tuple(sorted(set(hits.values())))

    # Integral weighted chain-cover bound on any available orbit selectors.
    src, dst = 2*n, 2*n+1
    arcs = ([(i,n+j,4097) for i,j in edges] +
            [(src,i,w[i]) for i in range(n)] +
            [(n+i,dst,w[i]) for i in range(n)])
    ii,jj,vv = zip(*arcs)
    cap = csr_matrix((np.array(vv,dtype=np.int32),(ii,jj)),shape=(dst+1,dst+1))
    cap.sort_indices()
    L = np.arange(cap.indptr[src],cap.indptr[src+1])
    R = np.array([cap.indptr[n+i] for i in range(n)])
    assert list(cap.indices[L])==list(range(n)) and all(cap.indices[R]==dst)
    @lru_cache(maxsize=200000)
    def weight(mask):
        return sum(w[i] for i in bits(mask))
    def width(av):
        v = [w[i] if av>>i&1 else 0 for i in range(n)]
        cap.data[L] = cap.data[R] = v
        f = maximum_flow(cap,src,dst)
        ub = sum(v)-int(f.flow_value)
        if ub < 793:
            return ub, 0
        residual = cap-f.flow
        residual.eliminate_zeros()
        reach = set(breadth_first_order(residual,src,directed=True,
                                        return_predecessors=False))
        a = sum(1<<i for i in bits(av) if i in reach and n+i not in reach)
        assert weight(a)==ub
        assert not any((a>>i)&(a>>j)&1 for i,j in edges)
        return ub,a

    done, stats, used, leaves = set(), Counter(), Counter(), Counter()
    print(name, "orders/orbits/six-orbits/comparabilities",len(group),n,len(six),
          len(edges),flush=True)
    def visit(av,depth):
        if monotonic()-start > seconds:
            raise TimeoutError
        if av in done:
            stats["memo"]+=1
            return None
        stats["width calls"]+=1
        ub,a = width(av)
        if ub<793:
            leaves[ub]+=1
            done.add(av)
            return None
        best = None
        for s,hs in rows.items():
            lost = {h&a for h in hs}
            if 0 in lost:
                continue
            costs = sorted(map(weight,lost))
            key = (costs[0], -sum(c<ub-792 for c in costs), -len(lost), -s)
            if best is None or key>best[0]:
                best = (key,s,hs)
        if best is None:
            return a
        _,s,hs = best
        used[s]+=1
        stats["max branch depth"]=max(stats["max branch depth"],depth)
        # Missing T forces deletion of every available orbit realizing T.
        # A larger deletion need not be explored if a smaller one is a subset.
        cuts = []
        for c in sorted({h&av for h in hs},key=lambda x:(x.bit_count(),x)):
            assert c
            if not any((k&c)==k for k in cuts):
                cuts.append(c)
        for c in cuts:
            ans = visit(av & ~c,depth+1)
            if ans is not None:
                return ans
        done.add(av)
        return None

    try:
        ans = visit((1<<n)-1,0)
    except TimeoutError:
        print("INCOMPLETE",dict(stats),"closed states",len(done),flush=True)
        return
    print("search",dict(stats),"branch counts by six-set mask",sorted(used.items()),
          "pruned leaves",sum(leaves.values()),"largest leaf bound",max(leaves,default=None),
          flush=True)
    if ans is None:
        print(name,"INFEASIBLE at 793",flush=True)
        return
    F = sorted(a for i in bits(ans) for a in orbs[i])
    assert len(F)>=793
    assert all((a&b)!=a for k,a in enumerate(F) for b in F[k+1:])
    cert = []
    for s in range(4096):
        if s.bit_count()==6:
            tr = {a&s for a in F}
            cert.append(next(t for t in range(s+1) if (t&s)==t and t not in tr))
    assert len(cert)==924
    print("COUNTEREXAMPLE",name,"size",len(F),"orbit representatives",
          [reps[i] for i in bits(ans)],"missing masks in increasing six-mask order",cert,
          flush=True)

experiment("full",full,100)
experiment("rotations",rot,173)
```
