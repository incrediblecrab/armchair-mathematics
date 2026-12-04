```python
from collections import Counter
from functools import cache
from math import comb

# Rebuild the only q=3 tie from its branch IDs, then check it independently
# using edge-subset inclusion-exclusion rather than the coloring recurrence.
M = 2**61 - 1
rows = [
    (331093853, (0, 12, 520, 1351), 1852732321967427973),
    (362390516, (1, 1, 6, 192, 2434), 2229864686478298858),
]
children, spans = [], [range(0)]

def multisets(rem, lo=0):
    if rem == 0:
        yield ()
        return
    for s in range(1, rem//2 + 1):
        for i in range(max(lo, spans[s].start), spans[s].stop):
            for tail in multisets(rem-s, i):
                yield (i,) + tail
    for i in range(max(lo, spans[rem].start), spans[rem].stop):
        yield (i,)

for s in range(1, 12):
    first = len(children)
    children.extend(multisets(s-1))
    spans.append(range(first, len(children)))

@cache
def code(i):
    return "(" + "".join(sorted(code(j) for j in children[i])) + ")"

def rebuild(ids):
    edges = []
    def attach(v, ch):
        for i in ch:
            w = len(edges) + 1
            edges.append((v, w))
            attach(w, children[i])
    attach(0, ids)
    sizes = [len(code(i))//2 for i in ids]
    assert len(edges) == 27 and sum(sizes) == 27 and max(sizes) < 14
    return "(" + "".join(sorted(code(i) for i in ids)) + ")", edges, sizes

def forest_histogram(edges):
    adj = [[] for _ in range(28)]
    for v,w in edges:
        adj[v].append(w)
        adj[w].append(v)
    def visit(v, parent):
        states = {(1, ()): 1}
        for w in adj[v]:
            if w == parent:
                continue
            child = visit(w, v)
            nxt = Counter()
            for (r, a), x in states.items():
                for (s, b), y in child.items():
                    nxt[r+s, tuple(sorted(a+b))] += x*y       # edge retained
                    nxt[r, tuple(sorted(a+b+(s,)))] += x*y   # edge omitted
            states = nxt
        return states
    hist = Counter()
    for (r, a), x in visit(0, -1).items():
        hist[tuple(sorted(a+(r,)))] += x
    by_length = Counter()
    for a,x in hist.items():
        assert sum(a) == 28
        by_length[len(a)] += x
    assert all(by_length[k] == comb(27,k-1) for k in range(1,29))
    return hist

D = [1]
for j in range(1,29):
    old = D
    D = old + [0]*j
    for k,x in enumerate(old):
        D[k+j] -= x
assert len(D) == 407

def cleared(hist):
    out = [0]*379
    for parts, nforests in hist.items():
        a = D.copy()
        for s in parts:
            for j in range(s,len(a)):
                a[j] += a[j-s]
            assert not any(a[-s:])  # exact division by 1-q^s
            del a[-s:]
        assert len(a) == len(out)
        sign_count = (-1)**(28-len(parts))*nforests
        for j,x in enumerate(a):
            out[j] += sign_count*x
    return out

def evaluate(a,q):
    x = 0
    for c in reversed(a):
        x = (x*q+c) % M
    return x

def series_coefficient(num,k):
    a = num[:k+1]
    for s in range(1,29):
        for j in range(s,k+1):
            a[j] += a[j-s]
    return a[k]

codes, nums = [], []
for rank, ids, expected9 in rows:
    canon, edges, sizes = rebuild(ids)
    hist = forest_histogram(edges)
    num = cleared(hist)
    residues = [evaluate(num,q)*pow(evaluate(D,q),-1,M)%M for q in (3,9)]
    assert residues == [1983158808474854596, expected9]
    codes.append(canon)
    nums.append(num)
    print("rank", rank, "centroid branch sizes", sizes, "canonical code", canon)
    print("edges", edges)
    print("P(3), P(9) mod M from integer forest numerator:", *residues)

assert codes[0] != codes[1]
k = next(i for i in range(379) if nums[0][i] != nums[1][i])
values = [series_coefficient(num,k) for num in nums]
assert values[0]-values[1] == nums[0][k]-nums[1][k]
print("Exact stable series agree at weights 0 through", k-1,
      "; first differing weight", k, "; coefficients in rank order:", *values)
```
