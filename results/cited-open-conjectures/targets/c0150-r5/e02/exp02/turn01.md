```python
from collections import Counter
from functools import cache
from math import comb
import networkx as nx

def rooted(g, v, parent=None):
    return tuple(sorted(rooted(g, w, v) for w in g[v] if w != parent))

def unrooted(g):
    degree = dict(g.degree())
    leaves = [v for v in g if degree[v] <= 1]
    remaining = len(g)
    while remaining > 2:
        remaining -= len(leaves)
        new = []
        for v in leaves:
            for w in g[v]:
                degree[w] -= 1
                if degree[w] == 1:
                    new.append(w)
        leaves = new
    return min(rooted(g, v) for v in leaves)

def deleted(g, v):
    h = g.copy()
    h.remove_node(v)
    return tuple(sorted(unrooted(h.subgraph(c)) for c in nx.connected_components(h)))

def attach(g, parent, shape):
    v = len(g) + 1  # host and graft labels start at 1 and are consecutive
    g.add_edge(parent, v)
    for child in shape:
        attach(g, v, child)

def host(k, B):
    g = nx.path_graph(range(1, 3*k))  # u_0 deleted; u_i has label 3*i
    for j in range(k):
        attach(g, 3*j+1, A)
        attach(g, 3*j+2, B)
    return g

def graft(g, v, R):
    h = g.copy()
    attach(h, v, R)
    return h

shapes = {1: [()]}
for n in range(2, 7):
    shapes[n] = sorted({rooted(g, v) for g in nx.nonisomorphic_trees(n) for v in g})
assert [len(x) for x in shapes.values()] == [1, 1, 2, 4, 9, 20]
A = ((), ())
Bs = [(n,t) for n in range(1,6) for t in shapes[n] if t != A]
Rs = [(n,t) for n in range(1,7) for t in shapes[n]]

P, Q, N = 998244353, (3, 9), 71
inv = {q: [0] + [pow((1-pow(q,j,P)) % P, -1, P) for j in range(1,N+1)] for q in Q}

@cache
def modular(q, t):
    f = [0, 1]
    for child in t:
        b, s = modular(q, child)
        factor = (s,) + tuple(-x for x in b[1:])
        prod = [0] * (len(f) + len(b) - 1)
        for i, x in enumerate(f):
            for j, y in enumerate(factor):
                prod[i+j] += x*y
        f = [x % P for x in prod]
    return tuple(f), sum(x*y for x,y in zip(f,inv[q])) % P

# Independent exact coloring counts through weight W. A color above W cannot
# contribute. Each base-2^bits digit holds one coefficient without carries:
# even unrestricted colorings of total weight <= W number at most C(N+W,W).
W = 48
bits = comb(N+W,W).bit_length() + 1
mask = (1 << (bits*(W+1))) - 1
digit = (1 << bits) - 1

@cache
def packed(t):
    f = [1 << (bits*c) for c in range(W+1)]
    for child in t:
        b, s = packed(child)
        f = [(x*(s-y)) & mask for x,y in zip(f,b)]
    return tuple(f), sum(f) & mask

stats = {}
weights = Counter()
longest = None
survivors = []
sample = None
for k in range(3,7):
    for i in range(1,(k+1)//2):
        st = stats[k,i] = Counter()
        for nb,B in Bs:
            g = host(k,B)
            u,v = 3*i, 3*(k-i)
            assert len(g) == k*(6+nb)-1 and nx.is_tree(g)
            assert deleted(g,u) == deleted(g,v)
            U,V = rooted(g,u), rooted(g,v)
            st["hosts"] += 1
            st["equivalent_roots"] += int(U == V)
            moments = {}
            for q in Q:
                f,s = modular(q,U)
                h,t = modular(q,V)
                assert s == t and f[1] == h[1]
                delta = [a-b for a,b in zip(f,h)]
                moments[q] = [sum(x*inv[q][d+j] for d,x in enumerate(delta)) % P
                              for j in range(7)]
                assert moments[q][0] == 0
            fu,su = packed(U)
            fv,sv = packed(V)
            assert su == sv
            for nr,R in Rs:
                left,right = graft(g,u,R), graft(g,v,R)
                if unrooted(left) == unrooted(right):
                    st["iso_grafts"] += 1
                    continue
                st["tested"] += 1
                diffs = []
                for q in Q:
                    fr,_ = modular(q,R)
                    diff = -sum(x*y for x,y in zip(fr,moments[q])) % P
                    diffs.append(diff)
                    if B == R == ():
                        assert diff == (modular(q,rooted(left,1))[1] -
                                        modular(q,rooted(right,1))[1]) % P
                st["zero3"] += int(diffs[0] == 0)
                st["zero9"] += int(diffs[1] == 0)
                if diffs == [0,0]:
                    survivors.append((k,i,B,R))
                fr,sr = packed(R)
                a = sum(x*(sr-y) for x,y in zip(fu,fr)) & mask
                b = sum(x*(sr-y) for x,y in zip(fv,fr)) & mask
                xor = a ^ b
                if not xor:
                    st["agree_through_48"] += 1
                    continue
                w = ((xor & -xor).bit_length()-1)//bits
                ca,cb = (a >> (bits*w)) & digit, (b >> (bits*w)) & digit
                record = (w,k,i,B,R,len(left),ca,cb,tuple(diffs))
                weights[w] += 1
                if longest is None or w > longest[0]:
                    longest = record
                if k == 3 and B == R == ():
                    sample = record
            packed.cache_clear()
            modular.cache_clear()

cols = ["hosts","equivalent_roots","iso_grafts","tested","zero3","zero9","agree_through_48"]
print("k i", *cols)
for (k,i),st in stats.items():
    print(k,i,*(st[c] for c in cols))
print("first differing stable weight : number of nonisomorphic graft comparisons", sorted(weights.items()))
print("record format: (weight,k,i,B,R,order,left coefficient,right coefficient,left-right residues at 3 and 9)")
print("single-leaf example:", sample)
print("longest agreement with a known first difference:", longest)
print("nonisomorphic double-zero candidates (k,i,B,R):", survivors)
```
