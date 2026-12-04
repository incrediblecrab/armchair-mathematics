```python
from itertools import product

def test(n):
    m = n // 2
    assert m % 2 == 0
    mask = (1 << m) - 1
    # Translate the singleton to x=0 and its same-colour full fibre to height 0.
    # The four full positions are (0,0),(1,a),(0,b),(1,c); singleton (0,e).
    # Leave one point unpaired in fibre 0 and two in fibre 2. Pair one
    # fibre-0 point with the singleton. All remaining pairs are within fibres.
    pure = [i for i, t in enumerate((m//2-1, m//2, m//2-1, m//2))
            for _ in range(t)]
    assert len(pure) == 2*m-2

    def witness(history, heights, k, residue, e=None):
        counts = [int(e is not None), 0, 0, 0]
        for j in range(len(history)-1, 0, -1):
            if (history[j-1][k] >> residue) & 1:
                continue
            assert k > 0
            i = pure[j-1]
            counts[i] += 2
            residue = (residue-heights[i]) % m
            k -= 1
        assert (k, residue) == (0, 0)
        # Rebuild actual distinct points, correcting the sum in one partial fibre.
        i = next(i for i, s in enumerate(counts) if 0 < s < m)
        base = sum(s*((j % 2)+s-1) for j, s in enumerate(counts))
        assert base % 2 == 0
        delta = (-base//2) % m
        shift, extra = divmod(delta, counts[i])
        points = [] if e is None else [(0, e)]
        for j, s in enumerate(counts):
            for t in range(s):
                z = t + (shift + int(t >= s-extra) if j == i else 0)
                assert 0 <= z < m
                points.append((j % 2 + 2*z, heights[j]))
        assert len(points) == len(set(points)) == n
        assert all(sum(col) % n == 0 for col in zip(*points))

    core_cases = singleton_cases = 0
    for a, b, c in product(range(0,n,2), range(1,n,2), range(1,n,2)):
        heights = (0, a, b, c)
        # Each pair has quotient sum (0,2v). Track the number of pairs
        # and their total v in C_m, retaining prefixes for witness recovery.
        d = [1] + [0]*m
        history = [d]
        for j, i in enumerate(pure, 1):
            v = heights[i] % m
            old = d
            d = old.copy()
            for k in range(1, min(j,m)+1):
                bits = old[k-1]
                d[k] |= ((bits << v) & mask) | (bits >> (m-v))
            history.append(d)
            if d[m] & 1:
                break
        if d[m] & 1:
            witness(history, heights, m, 0)
            core_cases += m-1  # Same concrete witness for every allowed e.
        else:
            for e in range(2,n,2):
                target = (-e//2) % m
                assert (d[m-1] >> target) & 1, (n, heights, e)
                witness(history, heights, m-1, target, e)
                singleton_cases += 1
    total = core_cases + singleton_cases
    assert total == m**3*(m-1)
    print(n, total, core_cases, singleton_cases, total*n*n, flush=True)

print("n | translation classes | certified without singleton | certified using singleton | labelled sets")
for n in (4, 12, 36, 48, 60, 64):
    test(n)
```
