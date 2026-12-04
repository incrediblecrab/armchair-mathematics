```python
from itertools import product, combinations
from collections import Counter
import numpy as np

F = range(5)
V = range(50)
bit = [1 << x for x in V]
full = (1 << 50) - 1
seed = [0] * 50

def edge(u, v):
    seed[u] |= bit[v]
    seed[v] |= bit[u]

# p(i,j)=5i+j; q(h,l)=25+5h+l.
for i, j in product(F, repeat=2):
    edge(5*i+j, 5*i+(j+1)%5)
    edge(25+5*i+j, 25+5*i+(j+2)%5)
    for h in F:
        edge(5*i+j, 25+5*h+(j+i*h)%5)
assert all(n.bit_count() == 7 for n in seed)

def translated(S, d):
    return tuple(sorted(x-x%5+(x%5+d)%5 for x in S))

# Simultaneously translating all columns preserves every individual completion.
reps = [s for s in combinations(V, 4)
        if s[0]%5 == 0 and all(s <= translated(s,d) for d in range(1,5))]
assert len(reps)*5 == 230300
a,b,c,d = np.array(reps, dtype=np.intp).T
seedclosed = np.array([seed[x] | bit[x] for x in V], dtype=np.uint64)
missing = np.uint64(full) ^ (seedclosed[a] | seedclosed[b] | seedclosed[c] | seedclosed[d])

def first_path(adj):
    def extend(path, available):
        v = path[-1]
        cand = adj[v] & available
        later = available & ~(adj[v] | bit[v])
        while cand:
            ubit = cand & -cand
            cand ^= ubit
            u = ubit.bit_length()-1
            q = path + (u,)
            if len(q) == 7:
                return q
            ans = extend(q, later)
            if ans is not None:
                return ans
    for v in range(0,50,5):
        ans = extend((v,), full ^ bit[v])
        if ans is not None:
            return ans

def special_spectrum(adj):
    hist = Counter()
    def dfs(v, avail, length, new):
        cand = adj[v] & avail
        if length == 6:
            hist[new] += (cand & seed[v]).bit_count()
            hist[new+1] += (cand & ~seed[v]).bit_count()
            return
        later = avail & ~(adj[v] | bit[v])
        while cand:
            ubit = cand & -cand
            cand ^= ubit
            dfs(ubit.bit_length()-1, later, length+1, new+int(not (ubit & seed[v])))
    for v in range(0,50,5):
        dfs(v, full ^ bit[v], 1, 0)
    assert all((5*n)%2 == 0 for n in hist.values())
    return {k: 5*n//2 for k,n in sorted(hist.items()) if n}

f0 = tuple(i*i%5 for i in F)
g0 = tuple((h*h+2)%5 for h in F)
params = []
good_f = 0
for tail in product(F, repeat=4):
    f = (0,) + tail
    choices = [sorted(set(F)-{(f[i]-i*h)%5 for i in F}) for h in F]
    if all(choices):
        good_f += 1
        params.extend((f,g) for g in product(*choices))
params.sort(key=lambda fg: fg != (f0,g0))
assert params[0] == (f0,g0)
print("admissible f, (f,g):", good_f, len(params), flush=True)

joint, domhist, first_new = Counter(), Counter(), Counter()
survivors = []
for f,g in params:
    colors = [(j+s)%5 for s in f+g for j in F]
    cliques = [sum(bit[x] for x in V if colors[x] == k) for k in F]
    clique = [cliques[k] for k in colors]
    assert all(not (seed[x] & clique[x]) for x in V)
    adj = [seed[x] | (clique[x] ^ bit[x]) for x in V]
    m = np.array(clique, dtype=np.uint64)
    domrows = (missing & ~(m[a] | m[b] | m[c] | m[d])) == 0
    ndom = 5 * int(np.count_nonzero(domrows))
    path = first_path(adj)
    if path:
        assert len(set(path)) == 7
        assert all(bool(adj[path[i]] & bit[path[j]]) == (j == i+1)
                   for i,j in combinations(range(7),2))
        nnew = sum(not (seed[u] & bit[v]) for u,v in zip(path,path[1:]))
        assert 2 <= nnew <= 3
        first_new[nnew] += 1
    joint[bool(ndom), bool(path)] += 1
    domhist[ndom] += 1
    if not ndom and not path:
        survivors.append((f,g))
    if (f,g) == (f0,g0):
        print("quadratic: dom4 count, first dom4, induced P7, all unoriented P7 by new edges:",
              ndom, reps[int(np.flatnonzero(domrows)[0])] if ndom else None,
              path, special_spectrum(adj), flush=True)
print("color family (has dom4, has P7):", dict(joint))
print("dom4 count range:", min(domhist), max(domhist), "; zero:", domhist[0])
print("new edges in first P7 witnesses:", dict(first_new))
print("color W4 inputs:", len(survivors), survivors[:5])
```
