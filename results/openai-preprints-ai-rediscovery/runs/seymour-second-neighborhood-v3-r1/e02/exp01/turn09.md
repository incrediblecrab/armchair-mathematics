```python
from itertools import combinations

# Delete 0 from a Paley tournament. Test whether a shortest marked cycle can
# satisfy BOTH the Hall constraints and the requirement that deleting the cycle
# rescues a previously bad outside vertex. Also test simultaneous row pruning.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def subs(m):
    u = m
    while True:
        yield u
        if not u:
            break
        u = (u - 1) & m

def test(p):
    Q = {x*x % p for x in range(1, p)}
    V = (1 << p) - 2
    H = sum(1 << x for x in Q)
    N = [sum(1 << w for w in bits(V) if (w-v) % p in Q) for v in range(p)]
    def cover(U, omit=0):
        R = U
        for u in bits(U & ~omit):
            R |= N[u]
        return R

    marks = [0]*p
    for v in bits(V):
        F, R = N[v], cover(N[v])
        assert R == V ^ (1 << v)
        gap = 2*F.bit_count() - R.bit_count()
        assert gap == (1 if v in Q else -1)
        if gap == 1:
            for x in bits(F):
                assert cover(F ^ (1 << x)) == R
            marks[v] = F
    assert all(any(marks[v] >> w & 1 for v in Q) for w in bits(V))
    assert all(x == y or N[x] & ~N[y] for x in bits(V) for y in bits(V))

    rescues = []
    for tri in combinations(sorted(Q), 3):
        C = sum(1 << i for i in tri)
        if not all((marks[i] & C).bit_count() == 1 for i in tri):
            continue
        newly_good = 0
        for b in bits(H & ~C):
            U = N[b] & ~C
            if (cover(U) & ~C).bit_count() >= 2*U.bit_count():
                newly_good += 1
        assert newly_good
        rescues.append(newly_good)

    # Square multiplications are transitive on H. Fix bad source v=1.
    # Among all OTHER bad sources whose rows might be pruned, only those
    # in F affect this row's second neighborhood. For every retained U,
    # discard ALL contributions of these potentially altered intermediates.
    # If even this lower bound suffices, no joint pruning of those sources
    # can keep v bad unless all of its retained neighbors are altered.
    F = N[1]
    sub = list(subs(F))
    out = {U: cover(U) for U in sub}
    strict_slack = min(out[U].bit_count()-2*U.bit_count() for U in sub if U and U != F)
    assert strict_slack >= 1
    worst = {}
    for M in subs(F & H):
        val = min((U | out[U & ~M]).bit_count()-2*U.bit_count()
                  for U in sub if U != F and U & ~M)
        n = M.bit_count()
        worst[n] = min(worst.get(n, val), val)
    print(f"p={p}, bad={len(Q)}, marked triangles={len(rescues)}, "
          f"newly good bad outsiders per triangle={min(rescues)}..{max(rescues)}, "
          f"minimum nonempty proper Hall slack={strict_slack}, "
          f"worst stable-cover slack by number of other altered high neighbors="
          f"{[worst[i] for i in sorted(worst)]}", flush=True)

for p in (11, 19, 23, 31):
    test(p)
```
