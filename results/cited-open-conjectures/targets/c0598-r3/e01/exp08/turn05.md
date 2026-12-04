```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import reduce
from operator import or_

V = list(combinations(range(5), 2))
N = [sum(1 << j for j, b in enumerate(V) if set(a).isdisjoint(b)) for a in V]
D = [m | (1 << i) for i, m in enumerate(N)]
U = (1 << 10) - 1

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length() - 1
        m ^= u

dom = [q for q in combinations(range(10), 3) if reduce(or_, (D[i] for i in q)) == U]
extendible = {i for q in dom for i in q}
assert len(extendible) == 10
assert all(reduce(or_, (D[j] for j in bits(D[i]))) == U for i in range(10))

# Local certificates for a uniform three-cop strategy:
# A: two guards can cross simultaneously onto distinct bags of a dominating
# triple, leaving its third bag for the mobile cop.
# B: the mobile cop can cross onto a bag that guards all local crossing
# endpoints, then the two guards can enter and complete its dominating triple.
# Requiring the B bag itself to have a nonzero port also bounds setup time.
pairs = {(i, j) for q in dom for i, j in permutations(q, 2)}
compatible = [sum(1 << j for j in range(10) if any((i, j) in pairs for i in bits(s)))
              for s in range(U+1)]
guard = [sum(1 << i for i in extendible if not (m & ~D[i])) for m in range(U+1)]
counts, labelled = Counter(), Counter()
for s in range(1, U+1):
    for t in range(1, U+1):
        m = s | t
        A = bool(compatible[s] & t)
        B = bool(guard[m] & m)
        assert A or B, (s, t)
        counts[A, B] += 1
        labelled[A, B] += 1 << m.bit_count()
assert sum(labelled.values()) == 7**10 - 2*3**10 + 1
print("local (two designated entries A, occupied guard bag B): support pairs, labelled masks")
for tag in sorted(counts):
    print(tag, counts[tag], labelled[tag])
print("covered ordered labelled template pairs:", sum(labelled.values())**2)

# Independently check the tight P7-free example using unordered cop placements.
a = (1,1,1,2,4,4,4,4,4,4)
b = (1,1,1,2,4,4,1,4,1,1)
vs = [(h,i,p) for h,row in enumerate((a,b)) for i,m in enumerate(row) for p in bits(m)]
g = [sum(1 << j for j,(l,y,q) in enumerate(vs) if i != j and
         ((h == l and (x == y or (N[x] >> y) & 1)) or (h != l and p == q != 0)))
     for i,(h,x,p) in enumerate(vs)]
n = len(g)
full = (1 << n) - 1
cl = [m | (1 << i) for i,m in enumerate(g)]

pc = Counter()
example = {}
def paths(q, allowed):
    if len(q) >= 2 and q[0] < q[-1]:
        pc[len(q)] += 1
        example.setdefault(len(q), q)
    v = q[-1]
    rest = allowed & ~cl[v]
    for w in bits(allowed & g[v]):
        paths(q + (w,), rest)
for i in range(n):
    paths((i,), full ^ (1 << i))
print("example n, edges, unoriented induced path counts:", n, sum(m.bit_count() for m in g)//2, sorted(pc.items()))
print("longest path witness (layer 0 followed by layer 1, bags lexicographic):", example[max(pc)])

def exact(t):
    cs = list(combinations_with_replacement(range(n), t))
    idx = {c:i for i,c in enumerate(cs)}
    moves = [sorted({idx[tuple(sorted(q))] for q in product(*(bits(cl[i]) for i in c))})
             for c in cs]
    occ = [reduce(or_, (1 << i for i in c)) for c in cs]
    W = [reduce(or_, (cl[i] for i in c)) for c in cs]
    hist = []
    while True:
        hist.append((sum(w.bit_count() for w in W), W.count(full)))
        if full in W:
            return hist, cs[W.index(full)], 0
        ready = [o | sum(1 << r for r in range(n) if cl[r] & ~w == 0)
                 for o,w in zip(occ,W)]
        nxt = [reduce(or_, (ready[j] for j in M)) for M in moves]
        if nxt == W:
            return hist, None, min((full ^ w).bit_count() for w in W)
        assert all(w & ~v == 0 for w,v in zip(W,nxt))
        W = nxt

for t in (2,3):
    hist, start, evasions = exact(t)
    print("example cops", t, "(winning placement/robber states, all-robber winning placements) by horizon:",
          hist, "first winning start:", start, "minimum evasive starts per placement:", evasions)
```
