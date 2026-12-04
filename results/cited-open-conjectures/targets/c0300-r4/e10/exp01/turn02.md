```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from importlib.util import find_spec
from time import monotonic
import networkx as nx

start = monotonic()
def clock():
    if monotonic() - start > 275:
        raise TimeoutError

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def graph(A):
    G = nx.empty_graph(len(A))
    G.add_edges_from((i,j) for i,x in enumerate(A) for j in bits(x) if i < j)
    return G

def rows(G):
    return tuple(sum(1 << j for j in G[i]) for i in range(len(G)))

def oracle(A):
    @lru_cache(None)
    def f(m):
        if not m:
            return 0
        b = m & -m
        return max(f(m ^ b), 1 + f((m ^ b) & ~A[b.bit_length()-1]))
    return f

if find_spec("pynauty"):
    import pynauty
    def key(A):
        return pynauty.certificate(pynauty.Graph(len(A), adjacency_dict={
            i:list(bits(x)) for i,x in enumerate(A)}))
elif find_spec("igraph"):
    import igraph
    def key(A):
        G = igraph.Graph(n=len(A), edges=[(i,j) for i,x in enumerate(A)
                                          for j in bits(x) if i < j])
        p = G.canonical_permutation()
        return tuple(sorted(G.permute_vertices(p).get_edgelist()))
else:
    def key(A):
        n = len(A)
        N = tuple(tuple(bits(x)) for x in A)
        def search(c):
            while True:
                sig = [(c[i], tuple(sorted(c[j] for j in N[i]))) for i in range(n)]
                idx = {s:k for k,s in enumerate(sorted(set(sig)))}
                nc = tuple(idx[s] for s in sig)
                stable = len(idx) == len(set(c))
                c = nc
                if stable:
                    break
            cells = [[] for _ in range(len(idx))]
            for i,k in enumerate(c):
                cells[k].append(i)
            if len(cells) == n:
                return tuple(sum(1 << c[j] for j in N[C[0]]) for C in cells)
            C = min((C for C in cells if len(C)>1), key=len)
            return min(search(c[:i] + (len(cells),) + c[i+1:]) for i in C)
        return search(tuple(x.bit_count() for x in A))

lo = lambda n: (3*n+7)//8
small = {}
for G in nx.graph_atlas_g():
    if not len(G) or not nx.is_connected(G):
        continue
    deg = [d for _,d in G.degree()]
    if min(deg) >= 3 or max(deg) > 3 or any(nx.triangles(G).values()):
        continue
    if nx.check_planarity(G)[0]:
        A = rows(G)
        small.setdefault((len(A), oracle(A)((1<<len(A))-1)), []).append(A)

# Only ported connected components are needed. A residual component
# without a port cannot reconnect to the deleted neighborhood.
@lru_cache(None)
def parts(n,a,k,smin=1):
    if n == 0:
        return ((),) if a == 0 else ()
    if k == 0 or a < lo(n):
        return ()
    out = []
    for s in range(smin,n+1):
        if 0 < n-s < s:
            continue
        for b in range(lo(s), min(s,a-lo(n-s))+1):
            tails = parts(n-s,a-b,k-1,s)
            if not tails:
                continue
            for H in conn(s,b):
                for tail in tails:
                    if not tail or len(tail[0]) != s or H <= tail[0]:
                        out.append((H,)+tail)
    return tuple(out)

def join(parts_):
    R,cm = [],[]
    for H in parts_:
        k = len(R)
        cm.append(((1<<len(H))-1)<<k)
        R.extend(x<<k for x in H)
    return tuple(R), cm

@lru_cache(None)
def conn(n,a):
    clock()
    if n<=7:
        return tuple(small.get((n,a), ()))
    if not lo(n)<=a<=n:
        return ()
    out, seen = [], set()
    for d in (1,2):
        r = n-d-1
        full = (1<<r)-1
        for b in range(max(lo(r),a-d),min(a-1,r)+1):
            for P in parts(r,b,2*d):
                clock()
                R,cm = join(P)
                deg = tuple(x.bit_count() for x in R)
                if sum(max(0,d-t) for t in deg)>2*d:
                    continue
                need1 = sum(1<<i for i,t in enumerate(deg) if t<d)
                need2 = sum(1<<i for i,t in enumerate(deg) if t+1<d)
                cap2 = sum(1<<i for i,t in enumerate(deg) if t<=1)
                ports = [i for i,t in enumerate(deg) if t<3]
                choices = ([0] if d==1 else []) + [1<<i for i in ports]
                choices += [(1<<i)|(1<<j) for i,j in combinations(ports,2)
                            if not R[i] & (1<<j)]
                f = oracle(R)
                for k,x in enumerate(choices):
                    for y in ((0,) if d==1 else choices[k:]):
                        one,two = x|y,x&y
                        if need1 & ~one or need2 & ~two or two & ~cap2:
                            continue
                        if any(not (m&one) for m in cm):
                            continue
                        # Selecting just one leaf cannot beat center + b.
                        if d==2 and max(1+b,2+f(full^one))!=a:
                            continue
                        A = list(R)+[0]*(d+1)
                        for j,z in enumerate((x,) if d==1 else (x,y),r):
                            A[j] = z | (1<<(n-1))
                            A[-1] |= 1<<j
                            for i in bits(z):
                                A[i] |= 1<<j
                        A = tuple(A)
                        h = key(A)
                        if h not in seen:
                            seen.add(h)
                            if nx.check_planarity(graph(A))[0]:
                                out.append(A)
                f.cache_clear()
    return tuple(out)

def survey(cores,n):
    hist, examples = Counter(), {}
    for A in cores:
        clock()
        G = graph(A)
        full = (1<<n)-1
        f = oracle(A)
        assert f(full)==8 and min(dict(G.degree()).values())==2
        ports = [i for i in G if G.degree(i)==2]
        B = []
        for k in range(1,min(6,len(ports))+1):
            for U in combinations(ports,k):
                m = sum(1<<i for i in U)
                if any(z&m==z for z in B) or f(full^m)==8:
                    continue
                G.add_edges_from((n,i) for i in U)
                ok = nx.check_planarity(G)[0]
                G.remove_node(n)
                if ok:
                    B.append(m)
        pair = next(((x,y) for x,y in combinations(B,2) if not x&y), None)
        sig = (len(ports),min((z.bit_count() for z in B),default=0),bool(pair))
        hist[sig] += 1
        if B and sig not in examples:
            examples[sig] = (nx.to_graph6_bytes(G,header=False).strip().decode(),
                             [hex(z) for z in (pair or (B[0],))])
        f.cache_clear()
    print("connected 21: (ports, smallest cofacial blocker or 0, disjoint pair)",
          sorted(hist.items()), flush=True)
    print("representatives and blocker masks",examples,flush=True)

try:
    # Odd target order precludes a missing cubic class at 13 or 21.
    for n,a in [(8,3),(13,5),(12,5),(15,6),(18,7),(21,8)]:
        C = conn(n,a)
        print("complete ported connected catalog",n,a,len(C),
              "seconds",round(monotonic()-start,1),flush=True)
    survey(C,21)
except TimeoutError:
    print("Time budget reached; only catalogs explicitly marked complete are exhaustive.")
```
