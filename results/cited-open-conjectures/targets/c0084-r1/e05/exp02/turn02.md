```python
from collections import Counter
from itertools import combinations

def check_rank(n):
    A = tuple(range(1, n + 1))
    refs = [(i, i, -1) for i in A] + [
        (i, j, a) for i, j in combinations(A, 2) for a in (1, -1)]
    maps = [{i: a*j, -i: -a*j, j: a*i, -j: -a*i} for i, j, a in refs]
    order = {a: r for r, a in enumerate((*A, *range(-n, 0)))}
    bit = {a: 1 << (abs(a)-1 + n*(a < 0)) for a in order}

    def length(h):
        seen = ans = 0
        for a in h:
            r = order[a]
            ans += (seen >> (r+1)).bit_count() + (n+1+a if a < 0 else 0)
            seen |= 1 << r
        return ans

    def stripping(h):
        v = list(h)
        word = []
        while True:
            i = next((j for j in range(n-1) if order[v[j]] > order[v[j+1]]), n-1)
            if i < n-1:
                v[i], v[i+1] = v[i+1], v[i]
            elif v[i] < 0:
                v[i] = -v[i]
            else:
                break
            word.append(i)
        assert tuple(v) == A and len(word) == length(h)
        return word

    def minimal(h, k):
        return (all(order[a] < order[b] for a, b in zip(h[:k], h[1:k]))
                and all(a > 0 for a in h[k:])
                and all(a < b for a, b in zip(h[k:], h[k+1:])))

    counts = Counter()
    for k in range(2, n):
        base = (1 << k)-1
        # s_k is absent from the support iff the first k signed values form [1,k].
        # Thus a reflection is missing at w0*h iff t([1,k]) = h([1,k]).
        missing = Counter(sum(bit[m.get(i, i)] for i in A[:k]) for m in maps)

        def has_positive_above(h):
            # For every subword g of a reduced word for h, compute g([1,k]).
            # Early exit is exact: the remaining letters can all be omitted.
            states = {base}
            for i in stripping(h):
                step = 1 if i < n-1 else n
                select = (1 << i) | (1 << (i+n)) if i < n-1 else 1 << i
                new = set()
                for b in states:
                    d = (b ^ (b >> step)) & select
                    c = b ^ d ^ (d << step)
                    if c != base and missing[c] == 0:
                        return True
                    new.add(c)
                states.update(new)
            return False

        for b, mult in missing.items():
            if b == base:
                continue
            assert mult == 1
            V = tuple(a for a in order if b & bit[a])
            h = V + tuple(a for a in A if a not in V and -a not in V)
            assert minimal(h, k)
            counts["zero"] += 1
            negs = sorted(-a for a in V if a < 0)
            eligible = has_positive_above(h)
            assert eligible == (len(negs) == 2 and {abs(a) for a in V} == set(A[:k])), (n,k,h)
            if not eligible:
                continue
            p, q = negs
            counts["eligible"] += 1
            before = length(h)
            positives, maximal_up = {}, {}
            for label, m in zip(refs, maps):
                z = tuple(m.get(a, a) for a in h)
                zb = sum(bit[a] for a in z[:k])
                if zb == base:
                    continue
                gap = before - length(z)
                if gap <= 0:
                    continue
                degree = n*n - missing[zb]
                if degree > n*n-1:
                    positives[label] = (gap, degree)
                if minimal(z, k):
                    maximal_up[label] = (gap, degree)
            assert positives == {(i,j,a): (1,n*n) for i in (p,q)
                                 for j in range(k+1,n+1) for a in (1,-1)}, (n,k,h,positives)
            expected = {(q,k+1,1): (1,n*n)}
            if q == k:
                expected[q,q,-1] = (2*(n-k)+1,n*n-1)
            else:
                expected[q,q+1,1] = (1,n*n-1)
            if p+1 < q:
                expected[p,p+1,1] = (1,n*n-1)
            assert maximal_up == expected, (n,k,h,maximal_up,expected)
            counts["positive_covers"] += len(positives)
            counts["simple_survivors" if q == k else "nonsimple_survivors"] += 1
    return counts

total = Counter()
for n in range(3, 15):
    result = check_rank(n)
    total.update(result)
    print(n, dict(result), flush=True)
print("TOTAL", dict(total))
```
