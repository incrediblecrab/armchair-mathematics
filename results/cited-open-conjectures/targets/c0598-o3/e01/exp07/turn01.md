```python
from itertools import combinations
from functools import lru_cache

def pairs(q):
    return [(1 << i) | (1 << j) for i, j in combinations(range(q), 2)]

def labels(mask):
    return tuple(i + 1 for i in range(mask.bit_length()) if mask >> i & 1)

def graph(m, n):
    A, B = pairs(m), pairs(n)
    a, b = len(A), len(B)
    row = (1 << b) - 1
    full = (1 << (a * b)) - 1
    repeat = full // row
    ahit = [sum(row << (i*b) for i, u in enumerate(A) if x & u) for x in A]
    bhit = [repeat * sum(1 << j for j, v in enumerate(B) if y & v) for y in B]
    closed = [(row << (i*b)) | (ra & cb) | (full ^ (ra | cb))
              for i, ra in enumerate(ahit) for cb in bhit]

    def representatives(q, subsets):
        index = {x: i for i, x in enumerate(subsets)}
        @lru_cache(maxsize=8192)
        def mask(history):
            cells = [(1 << q) - 1]
            for t in history:
                x = subsets[t]
                cells = [s for c in cells for s in (c & x, c & ~x) if s]
            reps = 0
            firsts = []
            for c in cells:
                e = c & -c
                rest = c ^ e
                if rest:
                    reps |= 1 << index[e | (rest & -rest)]
                for f in firsts:
                    reps |= 1 << index[e | f]
                firsts.append(e)
            return reps
        return mask

    areps, breps = representatives(m, A), representatives(n, B)

    @lru_cache(maxsize=8192)
    def expand_rows(mask):
        ans = 0
        while mask:
            z = mask & -mask
            ans |= row << ((z.bit_length()-1)*b)
            mask ^= z
        return ans

    def find(k):
        def extend(path, available):
            v = path[-1]
            choices = available & (closed[v] ^ (1 << v))
            if not choices:
                return None
            if len(path) + 1 == k:
                return path + ((choices & -choices).bit_length()-1,)
            if choices.bit_count() > 5:
                # The two coordinate permutations are independent and fix
                # every previous label setwise within each Venn cell.
                choices &= expand_rows(areps(tuple(s//b for s in path)))
                choices &= repeat * breps(tuple(s%b for s in path))
            remaining = available & ~closed[v]
            while choices:
                z = choices & -choices
                choices ^= z
                result = extend(path + (z.bit_length()-1,), remaining)
                if result is not None:
                    return result
            return None

        p = extend((0,), full)  # vertex-transitivity fixes the first vertex
        if p is None:
            return None
        w = [(A[s//b], B[s%b]) for s in p]
        assert len(set(w)) == k
        for i, (x, y) in enumerate(w):
            for j in range(i):
                u, v = w[j]
                assert (x == u or (bool(x & u) == bool(y & v))) == (i == j+1)
        return w
    return find

K = (6, 7, 8)
witness = {k: {} for k in K}
free = {k: set() for k in K}

def covered(k, m, n):
    return any(s <= m and t <= n for s, t in witness[k])

for m, n in sorted(((m, n) for m in range(4,17) for n in range(4,17)),
                   key=lambda p: (sum(p), p)):
    find = None
    for k in reversed(K):
        if max(m, n) > 2*k or covered(k, m, n):
            continue
        if find is None:
            find = graph(m, n)
        w = find(k)
        if w is None:
            free[k].add((m, n))
        else:
            for h in K:
                if h <= k and max(m, n) <= 2*h and not covered(h, m, n):
                    witness[h][m, n] = [(labels(x), labels(y)) for x, y in w[:h]]

for k in K:
    cap = 2*k
    for m in range(4, cap+1):
        for n in range(4, cap+1):
            assert ((m,n) in free[k]) != covered(k, m, n)
    print("k", k, "free capped pairs", len(free[k]), "of", (cap-3)**2)
    print("max free n for each m=4..cap (None if empty; cap includes all larger n):",
          [max((n for s,n in free[k] if s == m), default=None) for m in range(4,cap+1)])
    for p,w in sorted(witness[k].items()):
        print("minimal path-positive pair", p, "path", w)
```
