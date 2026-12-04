```python
from collections import Counter
from functools import cache

@cache
def cyclic_rows(m, k):
    # First k rows are the identity; any cyclic block of k rows is a basis.
    I = tuple(1 << j for j in range(k))
    if m == k:
        return I
    if m >= 2*k:
        return I + cyclic_rows(m-k, k)
    h = m-k
    low = cyclic_rows(m, h)
    # If low = [I_h; A], its binary dual is [A^T; I_k].
    # Rotate to put I_k first. Complements of cyclic intervals are cyclic intervals.
    A = low[h:]
    return I + tuple(sum(((r >> i) & 1) << j for j, r in enumerate(A))
                     for i in range(h))

def rank(rows):
    piv = {}
    for r in rows:
        while r:
            j = r.bit_length()-1
            if j not in piv:
                piv[j] = r
                break
            r ^= piv[j]
    return len(piv)

def labels(m, a, b):
    # A translated B has b successive columns modulo m, a of them doubled.
    # Projection gives b independent low labels; differences in the doubled
    # columns give a independent high labels, even if a run crosses the seam.
    u, v = cyclic_rows(m, b), cyclic_rows(m, a)
    return u + tuple(x | (y << b) for x, y in zip(u, v))

def interval(n, k, i):
    return tuple((i-j) % n for j in range(k))

npatterns = ntranslates = 0
for m in range(4, 41):
    n = 2*m
    runs = {k: [interval(n,k,i) for i in range(n)] for k in range(2,m)}
    for b in range(3,m):
        for a in range(2,b):
            L = labels(m,a,b)
            for i in range(n):
                B = runs[a][i] + runs[b][(i+m) % n]
                assert rank(L[t] for t in B) == a+b, (m,a,b,i)
            npatterns += 1
            ntranslates += n
print("Exact full-rank restrictions on all translates:",
      npatterns, "(m,a,b) triples,", ntranslates, "translate checks; m=4..40")

m,a,b,w = 4,2,3,3
n = 2*m
L = labels(m,a,b)
code = [sum((((s & z).bit_count() & 1) << i) for i,z in enumerate(L))
        for s in range(1 << (a+b))]
assert len(set(code)) == 1 << (a+b)
def mask(k,i):
    return sum(1 << j for j in interval(n,k,i))
Bs = [mask(a,i) | mask(b,i+m) for i in range(n)]
windows = [t for i in range(w) for t in (mask(a,i),mask(b,i+m))]
score = [sum((S & t) == t for t in windows) for S in range(1 << n)]
H = Counter()
witness = {}
for S,j in enumerate(score):
    for T,k in enumerate(score):
        if not any((S & T & B) == B for B in Bs):
            H[j,k] += 1
            witness.setdefault(min(j,k), (S,T,j,k))
q = 1 + max(min(j,k) for j,k in H)
unseen = set(range(1 << n))
occupancy = Counter()
while unseen:
    rep = min(unseen)
    coset = {rep ^ c for c in code}
    assert coset <= unseen
    unseen -= coset
    occupancy[sum(score[S] >= q for S in coset)] += 1
print("Small certificate: labels", L, "P", [score.count(j) for j in range(2*w+1)],
      "q", q, "bad pair at q-1 (S,T,j,k)", witness[q-1],
      "bad ordered pairs at threshold", sum(v for (j,k),v in H.items() if min(j,k)>=q),
      "coset occupancy histogram", dict(sorted(occupancy.items())))
```
