```python
from collections import Counter
from itertools import combinations

N = 77
full = (1 << 38) - 1
bit = [0] + [1 << (min(x, N-x) - 1) for x in range(1, N)]

def extend_mask(used, A, x):
    for y in A:
        b = bit[(x-y) % N]
        if used & b:
            return None
        used |= b
    return used

def shapes(k, used):
    pool = [x for x in range(1, N) if not used & bit[x]]
    def visit(A, start, mask):
        if len(A) == k:
            # Keep the least translate containing 0; do not identify reflections.
            if all(A <= tuple(sorted((x-y) % N for x in A)) for y in A[1:]):
                yield A, mask
            return
        for i in range(start, len(pool) - (k-len(A)) + 1):
            x = pool[i]
            m = extend_mask(mask, A, x)
            if m is not None:
                yield from visit(A + (x,), i+1, m)
    yield from visit((0,), 0, used)

def opposite_offsets(A, B):
    base = [(x-y) % N for x in A for y in B]
    if len(set(base)) != len(base):
        return
    for u in range(N):
        forward = {(d-u) % N for d in base}
        both = forward | {(-d) % N for d in forward}
        if 0 not in both and len(both) == 2*len(base):
            yield u, both

def shift(A, u):
    return tuple(sorted((x+u) % N for x in A))

target = Counter({(x,j): 1 for x in range(N) for j in range(4)
                  if (x,j) not in ((0,0), (0,2))})
print("span | A0 rulers | (A0,A1) extensions | four-layer covers | "
      "offset pairs passing t^2 | certified sets", flush=True)

# Below span 21 there cannot be 21 distinct positive distances.
for span in (25, 26, 27, 21, 22, 23, 24):
    rulers = extensions = covers = opposite = hits = 0
    for mid in combinations(range(1, span), 5):
        A0 = (0,) + mid + (span,)
        distances = {y-x for x,y in combinations(A0, 2)}
        if len(distances) != 21:
            continue
        rulers += 1
        m0 = sum(bit[d] for d in distances)
        for A1, m1 in shapes(5, m0):
            extensions += 1
            for A2, m2 in shapes(4, m1):
                missing = full ^ m2
                assert missing.bit_count() == 1
                A3 = (0, missing.bit_length())
                covers += 1
                odd = list(opposite_offsets(A1, A3))
                for u, even_diffs in opposite_offsets(A0, A2):
                    for v, odd_diffs in odd:
                        if not even_diffs.isdisjoint(odd_diffs):
                            continue
                        assert len(even_diffs | odd_diffs) == 76
                        opposite += 1
                        for w in range(N):
                            L = (A0, shift(A1,w), shift(A2,u), shift(A3,w+v))
                            if len({(x-43*y) % N for j in range(4)
                                    for x in L[j] for y in L[(j-1) % 4]}) != 77:
                                continue
                            D = [(x,j) for j,A in enumerate(L) for x in A]
                            H = Counter(((x-pow(43,(j-k)%4,N)*y) % N, (j-k)%4)
                                        for x,j in D for y,k in D if (x,j)!=(y,k))
                            assert H == target
                            hits += 1
                            print("CERTIFIED layers:", L, "histogram by t-layer:",
                                  [[H[x,j] for x in range(N)] for j in range(4)],
                                  flush=True)
    print(span, rulers, extensions, covers, opposite, hits, sep=" | ", flush=True)
```
