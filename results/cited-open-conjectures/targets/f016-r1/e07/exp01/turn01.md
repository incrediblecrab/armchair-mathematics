```python
from collections import Counter
from math import comb

def determinant(cycles):
    d = [1]
    for ell in cycles:
        d += [0] * ell
        for i in range(len(d) - 1, ell - 1, -1):
            d[i] -= d[i - ell]
    return d

def traces(cycles, b, limit):
    d = determinant(cycles)
    terms = [(i, v) for i, v in enumerate(d) if v]
    unbounded = [1] + [0] * (b * limit)
    for ell in cycles:
        for i in range(ell, len(unbounded)):
            unbounded[i] += unbounded[i - ell]
    result = {}
    for a in range(2, b + 1):
        f = [sum(v * unbounded[a*m - i*(m+1)]
                 for i, v in terms if i*(m+1) <= a*m)
             for m in range(limit + 1)]
        assert f[0] == 1
        result[a] = [sum(v * f[k-4*i] for i, v in terms if 4*i <= k)
                     for k in range(limit + 1)]
    return result

def kraw(n, s):
    return [sum((-1)**i * comb(s, i) * comb(n-s, j-i)
                for i in range(max(0, j-n+s), min(s, j)+1))
            for j in range(n+1)]

def character_batches(b):
    unseen = set(range(1 << b))
    batches = Counter()
    reps = {}
    while unseen:
        mask = min(unseen) if b < 16 else next(iter(unseen))
        bits = [x for x in range(b) if mask >> x & 1]
        images = [sum(1 << (x ^ h) for x in bits) for h in range(b)]
        u = images.count(mask)
        unseen.difference_update(images)
        for nontrivial, count in [(False, 1), (True, u-1)]:
            if count:
                key = (len(bits), u, nontrivial)
                batches[key] += count
                reps.setdefault(key, mask)
    assert sum(count * (b//u)**2 for (s,u,nt),count in batches.items()) == b * (1 << b)
    return batches, reps

def transform(rows, weights, a, limit):
    return [sum(w * row[a][k] for row, w in zip(rows, weights))
            for k in range(limit+1)]

for b in (4, 8, 16):
    limit = 8*b
    A = [traces([1]*(2*b-2*j) + [2]*j, b, limit) for j in range(b+1)]
    B = [traces([2]*(b-2*j) + [4]*j, b, limit) for j in range(b//2+1)]
    batches, reps = character_batches(b)
    print("b, group order, irreps, batches:", b, b*(1<<b), sum(batches.values()), len(batches))
    totals = Counter()
    for a in range(2, b+1):
        D = 8*b - (2*b+a-1)//a
        x = {s: transform(A, kraw(b,s), a, limit) for s in range(b+1)}
        y = {s: transform(B, kraw(b//2,s//2), a, limit) for s in range(0,b+1,2)}
        dim = [0]*(limit+1)
        interior_min = first_min = sign_min = None
        sign5 = []
        first_negative = None
        for (s,u,nt), count in sorted(batches.items()):
            coeff = (1 << (b//2)) * (-1 if nt else u-1)
            for k in range(limit+1):
                num = x[s][k] + (coeff * y[s][k] if u > 1 else 0)
                v, rem = divmod(num, (1 << b)*u)
                assert rem == 0
                assert k <= D or v == 0
                dim[k] += count*(b//u)*v
                if 4 < k < limit:
                    totals["tested"] += count
                    totals["negative"] += count*(v < 0)
                    if v < 0 and first_negative is None:
                        first_negative = (a,k,s,u,nt,reps[(s,u,nt)],v)
                if 5 <= k <= D-4:
                    rec = (v,k,s,u,int(nt))
                    interior_min = rec if interior_min is None else min(interior_min,rec)
                    totals["interior_zero"] += count*(v == 0)
                    if s == b:
                        sign_min = rec if sign_min is None else min(sign_min,rec)
                if k == 5:
                    rec = (v,s,u,int(nt))
                    first_min = rec if first_min is None else min(first_min,rec)
                    if s == b:
                        sign5.append((int(nt),v))
        assert dim == A[0][a]
        assert dim[D] > 0
        print(" a",a,"D",D,"min[5,D-4] (mult,k,s,u,nt)",interior_min,
              "min@5",first_min,"all-flips@5 (nt,mult)",sign5,
              "negative",first_negative)
    print(" totals:",dict(totals),flush=True)
```
