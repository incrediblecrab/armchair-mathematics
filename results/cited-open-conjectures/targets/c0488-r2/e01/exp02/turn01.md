```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from math import comb, gcd, prod
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

triples = list(combinations_with_replacement(range(5), 3))
E = [tuple(t.count(i) for i in range(5)) for t in triples]
omega = sorted((e for e in E if 3 not in e[1:4]), reverse=True)
H = {r: sum(x*w for x, w in zip(omega[r-4], (27, 9, 3, 1)))
     for r in range(4, 36)}
T = sorted(range(1, 32), key=lambda s: (s.bit_count(), s))
coords = {s: [i for i in range(5) if s >> i & 1] for s in T}
support = [sum(1 << i for i in set(t)) for t in triples]
active = [sum(1 << s for s in T if m & s == m) for m in support]
all_strata = sum(1 << s for s in T)
rows = {s: {} for s in T}
compatible = {}
for i, j in combinations(range(35), 2):
    p = 35*i+j
    compatible[p] = all_strata & ~(active[i] ^ active[j])
    for s in T:
        rows[s][p] = (tuple(E[i][k]-E[j][k] for k in coords[s][1:])
                      if (active[i] & active[j]) >> s & 1 else None)

def relations(n, A):
    first, pairs = {}, []
    for j, (u, v, w) in enumerate(triples):
        h = (A[u]+A[v]+A[w]) % n
        i = first.setdefault(h, j)
        if i != j:
            pairs.append(35*i+j)
    return pairs

@lru_cache(maxsize=24000)
def lattice_index(k, generators):
    # Unimodular Euclidean row operations. The triangular pivot product
    # equals the product of the Smith factors; zero denotes deficient rank.
    R = list(generators)
    if len(R) < k:
        return 0
    index = 1
    for j in range(k):
        pivot = next((i for i in range(j, len(R)) if R[i][j]), None)
        if pivot is None:
            return 0
        R[pivot], R[j] = R[j], R[pivot]
        for i in range(j+1, len(R)):
            while R[i][j]:
                q = R[i][j] // R[j][j]
                R[i] = tuple(x-q*y for x, y in zip(R[i], R[j]))
                if R[i][j]:
                    R[i], R[j] = R[j], R[i]
        index *= abs(R[j][j])
    return index

def strata(pairs, n):
    live = all_strata
    for p in pairs:
        live &= compatible[p]
    out = []
    for s in T:
        if not (live >> s & 1):
            continue
        k = len(coords[s])-1
        if k:
            D = frozenset(rows[s][p] for p in pairs) - {None}
            idx = lattice_index(k, D)
            if not idx:
                return None
        else:
            idx = 1
        out.append((s, idx))
    assert out[-1][0] == 31 and out[-1][1] % n == 0
    return out

def certificate(n, A):
    pairs = relations(n, A)
    r = len(pairs)
    live = all_strata
    for p in pairs:
        live &= compatible[p]
    cert = []
    for s in T:
        if not (live >> s & 1):
            continue
        k = len(coords[s])-1
        D = [rows[s][p] for p in pairs if rows[s][p] is not None]
        diag = ()
        if k and D:
            M = smith_normal_form(Matrix(D), domain=ZZ)
            diag = tuple(abs(int(M[i, i])) for i in range(min(M.shape)) if M[i, i])
        cert.append((tuple(coords[s]), diag, prod(diag) if len(diag) == k else None))
    total = sum(v for _, _, v in cert) if all(v is not None for _, _, v in cert) else None
    fast = strata(pairs, n)
    assert total == (sum(v for _, v in fast) if fast is not None else None)
    print("CERT n,A,r,omega,H,strata(support,Smith,index),total:",
          n, A, r, omega[r-4], H[r], cert, total, flush=True)
    return total

assert certificate(15, (0, 1, 2, 4, 8)) == 16

tested, finite, priority, priority_finite, extra, equality = (Counter() for _ in range(6))
classes = raw = hits = 0
best, largest_extra, first_hit = {}, None, None
for n in range(12, 82):
    inv = [pow(i, -1, n) if gcd(i, n) == 1 else 0 for i in range(n)]
    seen = set()
    for abc in combinations(range(2, n), 3):
        if abc in seen:
            continue
        A = (0, 1) + abc
        # All normalized presentations under affine changes of character;
        # translation rescales projective coordinates, and units reindex t.
        equiv = set()
        for x in A:
            for y in A:
                u = inv[(y-x) % n]
                if u:
                    equiv.add(tuple(sorted(((z-x)*u) % n for z in A if z != x and z != y)))
        assert abc in equiv and seen.isdisjoint(equiv)
        seen.update(equiv)
        mult = len(equiv)
        classes += 1
        raw += mult
        pairs = relations(n, A)
        r = len(pairs)
        tested[r] += mult
        if r < 4:
            continue
        pr = 5 <= r <= 25 and n >= H[r]-2
        if pr:
            priority[r] += mult
        S = strata(pairs, n)
        if S is None:
            continue
        total = sum(v for _, v in S)
        assert n <= total <= 81
        finite[r] += mult
        if pr:
            priority_finite[r] += mult
        if total > n:
            extra[r] += mult
        if total == H[r]:
            equality[r] += mult
        if total > H[r]:
            hits += mult
            if first_hit is None:
                first_hit = (n, A)
        key = (total, total-n)
        if r not in best or key > best[r][0]:
            best[r] = (key, n, A)
        if largest_extra is None or total-n > largest_extra[0]:
            largest_extra = (total-n, n, A)
    assert len(seen) == comb(n-2, 3)
    if n in (30, 50, 70):
        print("through n =", n, "raw =", raw, "hits =", hits, flush=True)

assert raw == sum(comb(n-2, 3) for n in range(12, 82))
print("raw,affine classes,in-range,finite,priority,priority finite,extra,equality,hits:",
      raw, classes, sum(v for r,v in tested.items() if r >= 4), sum(finite.values()),
      sum(priority.values()), sum(priority_finite.values()), sum(extra.values()),
      sum(equality.values()), hits)
print("r H tested finite priority priority_finite extra equality best_total best_(n,A)")
for r in sorted(set(tested) & set(H)):
    b = best.get(r)
    print(r, H[r], tested[r], finite[r], priority[r], priority_finite[r],
          extra[r], equality[r], b[0][0] if b else None, b[1:] if b else None)
examples = set()
if largest_extra:
    examples.add(largest_extra[1:])
if first_hit:
    examples.add(first_hit)
if 19 in best:
    examples.add(best[19][1:])
if any(5 <= r <= 25 for r in best):
    r = max((r for r in best if 5 <= r <= 25),
            key=lambda r: (best[r][0][0]-H[r], best[r][0][1], best[r][0][0]))
    examples.add(best[r][1:])
for n, A in sorted(examples):
    certificate(n, A)
```
