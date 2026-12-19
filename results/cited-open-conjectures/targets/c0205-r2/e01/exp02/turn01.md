```python
from collections import Counter
from functools import reduce
from operator import or_
from random import Random

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def matching(rows, k):
    n = len(rows)
    high = sum(1 << j for j in range(n)
               if sum((r >> j) & 1 for r in rows) > k + 1)
    allowed = [r if r.bit_count() > k + 1 else r & high for r in rows]
    owner = [-1] * n

    def augment(i):
        for j in bits(allowed[i]):
            if seen[j]:
                continue
            seen[j] = True
            if owner[j] < 0 or augment(owner[j]):
                owner[j] = i
                return True
        return False

    for i in range(n):
        seen = [False] * n
        augment(i)

    deficit = owner.count(-1)
    U = sum(1 << i for i in set(range(n)) - set(owner))
    while True:
        V = reduce(or_, (allowed[i] for i in bits(U)), 0)
        assert all(owner[j] >= 0 for j in bits(V))
        W = U | reduce(or_, (1 << owner[j] for j in bits(V)), 0)
        if W == U:
            break
        U = W
    assert U.bit_count() - V.bit_count() == deficit
    return deficit, U, V, owner

def audit(rows, k):
    # Independently check expansion and find a tight-set witness for every edge.
    n = len(rows)
    unwitnessed = rows.copy()
    for U in range(1, 1 << n):
        size = U.bit_count()
        if size > n - k:
            continue
        union = repeated = 0
        for i in bits(U):
            repeated |= union & rows[i]
            union |= rows[i]
        assert union.bit_count() >= size + k
        if union.bit_count() == size + k:
            private = union & ~repeated
            for i in bits(U):
                unwitnessed[i] &= ~private
    assert not any(unwitnessed)

def experiment(n, k, trials):
    # A bit position denotes a left subset U. Planes encode the binary digits
    # of its current slack |N(U)|-|U|-k, simultaneously for all valid U.
    L = 1 << n
    groups = [bytearray((L + 7) // 8) for _ in range(n + 1)]
    for U in range(1, L):
        groups[U.bit_count()][U >> 3] |= 1 << (U & 7)
    groups = [int.from_bytes(g, "little") for g in groups]
    valid = sum(groups[1:n-k+1])
    whole = (1 << L) - 1
    has = [(whole // ((1 << (1 << i)) + 1)) << (1 << i) for i in range(n)]
    avoids = [valid]
    for h in has:
        avoids += [a & ~h for a in avoids]
    initial = [sum(groups[s] for s in range(1, n-k+1) if ((n-k-s) >> t) & 1)
               for t in range((n-k-1).bit_length())]

    hist = Counter()
    best = None
    for seed in range(trials):
        order = list(range(n*n))
        Random(100000 * (100*k+n) + seed).shuffle(order)
        rows = [L-1] * n
        cols = rows.copy()
        planes = initial.copy()
        tight = groups[n-k]
        for e in order:
            i, j = divmod(e, n)
            if min(rows[i].bit_count(), cols[j].bit_count()) == k+1:
                continue
            # Exactly these U lose j if ij is deleted.
            affected = has[i] & avoids[cols[j] ^ (1 << i)]
            if affected & tight:
                continue
            rows[i] ^= 1 << j
            cols[j] ^= 1 << i
            borrow = affected
            for t, p in enumerate(planes):
                planes[t] ^= borrow
                borrow &= ~p
                if not borrow:
                    break
            assert not borrow
            tight |= affected & ~reduce(or_, planes)

        d, U, V, owner = matching(rows, k)
        hist[d] += 1
        if best is None or d < best[0]:
            best = d, seed, rows, U, V, owner
        if d == 0:
            break
    audit(best[2], k)
    print(f"k={k} n={n} trials={sum(hist.values())} deficit_counts={dict(sorted(hist.items()))}",
          flush=True)
    return best

def main():
    for m in (5, 9, 13):
        rows = [(1 << i) | (1 << ((i+1) % m)) | (1 << m) for i in range(m)]
        rows.append((1 << m)-1)
        audit(rows, 2)
        assert matching(rows, 2)[0] == m-1
    print("Biwheel controls passed: deficits 4, 8, 12.", flush=True)
    for k in (2, 3, 4):
        closest = None
        for n in range(2*k+2, 15):
            best = experiment(n, k, 1024)
            if closest is None or best[0] < closest[0]:
                closest = best
            if best[0] == 0:
                print("PERFECT: k, n, seed, row masks, right-to-left matching:",
                      k, n, best[1], best[2], best[5], flush=True)
                return
        d, seed, rows, U, V, owner = closest
        print("CLOSEST: k, n, deficit, seed, row masks, Hall U, Hall N(U), right-to-left matching:",
              k, len(rows), d, seed, rows, U, V, owner, flush=True)

main()
```
