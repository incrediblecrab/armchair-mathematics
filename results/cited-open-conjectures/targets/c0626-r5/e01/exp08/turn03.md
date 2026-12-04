```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product

q = 16
h = q // 2
L = 6*q - 4
H = h*h
FULL = (1 << H) - 1

# In one row, a q-zero exists iff two blocks of h can be taken
# from individual columns (possibly both from the same column).
bylen = defaultdict(list)
sig = {}
neg = {}
for r in product(range(q), repeat=3):
    if sum(x//h for x in r) >= 2:
        continue
    bylen[sum(r)].append(r)
    residues = {(e % h, f % h)
                for e in range(r[1]+1) for f in range(r[2]+1)
                if 0 <= q-e-f <= r[0]}
    sig[r] = sum(1 << (e*h+f) for e, f in residues)
    neg[r] = sum(1 << (((-e) % h)*h + (-f) % h) for e, f in residues)

# At length q the first coordinate excludes mixed d=1,d=2 halves.
# In the d=2 half a mixed zero must take h terms from each row.
bot = defaultdict(Counter)
maxrow = max(bylen)
for a_len, aa in bylen.items():
    for b_len, bb in bylen.items():
        n = a_len+b_len
        if n < L-2*maxrow:
            continue
        for a in aa:
            for b in bb:
                if any(min(a[c], b[c]) >= h for c in range(3)):
                    continue
                if any(min(a[c], b[d])+min(a[d], b[c]) >= h
                       for c, d in ((0,1), (0,2), (1,2))):
                    continue
                bot[n][neg[a] | neg[b]] += 1

@lru_cache(None)
def minkowski(A, B):
    if not A or not B:
        return 0
    if A.bit_count()+B.bit_count() > H:
        return FULL
    ix = [divmod(i, h) for i in range(H) if (A >> i) & 1]
    jx = [divmod(i, h) for i in range(H) if (B >> i) & 1]
    return sum(1 << z for z in {((a+c) % h)*h + (b+d) % h
                                for a,b in ix for c,d in jx})

# Direct witness subclass: take exactly q from each d=1 row and
# exactly q from either d=2 row. Only the column residues remain.
rowsigs = {n: Counter(sig[r] for r in rr) for n, rr in bylen.items()}
total = simple = full_top = 0
for n, B in sorted(bot.items()):
    top = Counter()
    for i, U in rowsigs.items():
        for u, nu in U.items():
            for v, nv in rowsigs.get(L-n-i, {}).items():
                top[minkowski(min(u,v), max(u,v))] += nu*nv
    cnt = sum(top.values())*sum(B.values())
    hit = sum(nt*nb for t, nt in top.items() for b, nb in B.items() if t & b)
    total += cnt
    simple += hit
    full_top += top[FULL]*sum(B.values())
    print("bottom length", n, "q-free", cnt, "three-row witness", hit)
print("q=16 length=92 labelled q-free:", total,
      "certified by three-row profile:", simple,
      "full two-top-row column sumset:", full_top)

# Count indexed subsequences from the definitions for one explicit
# length-92, q-free matrix, without the three-row restriction.
M = [(15,7,7), (15,7,7), (15,7,7), (5,0,0)]
def half_counts(rows, d):
    dp = [defaultdict(int) for _ in range(3*q+1)]
    dp[0][(0,0,0)] = 1
    n = 0
    for u, row in enumerate(rows):
        for c, copies in enumerate(row):
            for _ in range(copies):
                n += 1
                for l in range(min(n, 3*q), 0, -1):
                    dest = dp[l]
                    for (y,e,f), cnt in dp[l-1].items():
                        dest[((y+d*u)%q, (e+(c==1))%h, (f+(c==2))%h)] += cnt
    return dp

A = half_counts(M[:2], 1)
B = half_counts(M[2:], 2)
for k in (1,3):
    counts = [sum(n * A[(k-j)*q].get(((-y)%q, (-e)%h, (-f)%h), 0)
                  for (y,e,f), n in B[j*q].items()) for j in range(k+1)]
    print("matrix", M, "length", k*q, "indexed counts by j:", counts,
          "total:", sum(counts))
```
