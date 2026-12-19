```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, factorial, prod

@cache
def parts(n, lo=1):
    if n == 0:
        return ((),)
    return tuple((j,) + r for j in range(lo, n + 1) for r in parts(n - j, j))

@cache
def centralizer(part):
    return prod((2 * j)**a * factorial(a) for j, a in Counter(part).items())

@cache
def even_counts(p, o):
    return tuple(((2*m + 1)**p + (-1)**(m*o) * (2*m + 1)**(p-o)) // 2
                 for m in range(2*p + 2))

@cache
def code_counts(weights):
    p = len(weights) - 1
    vals = []
    for m in range(2*p + 2):
        e, s = 2*(m//2) + 1, 2*((m+1)//2)
        vals.append(sum(a * e**(p-j) * s**j for j, a in enumerate(weights)))
    return tuple(vals)

@cache
def step_den(p):
    return tuple((-1)**j * comb(p+1, j) for j in range(p+2))

@cache
def ehr_num(p, vals):
    # The (p+1)-st step-two difference vanishes from degree 2p+2 on.
    D = step_den(p)
    return tuple(sum(D[j] * vals[i-2*j] for j in range(i//2 + 1))
                 for i in range(2*p + 2))

def times_factor(a, length, sign):
    b = list(a) + [0]*length
    for i, v in enumerate(a):
        b[i+length] += sign*v
    return b

def quotient(pos, neg, vals):
    p, d = len(pos), sum(pos) + sum(neg)
    assert vals[0] == 1
    a = times_factor(ehr_num(p, vals), 1, -1)
    for j in pos:
        a = times_factor(a, j, -1)
    for j in neg:
        a = times_factor(a, j, 1)
    numerator = tuple(a)
    D = step_den(p)
    q = []
    # The degree bound for an exact quotient is d. Test the entire residual.
    for i in range(d+1):
        v = a[i]
        q.append(v)
        for j, c in enumerate(D):
            a[i+2*j] -= v*c
    if any(a):
        return None, numerator
    assert q == q[::-1] and q[0] == 1
    return q, numerator

def summarize(label, d, order, rows):
    total = [0]*(d+1)
    seen = profiles = bad = bad_profiles = negative_profiles = 0
    witness = None
    h = None
    for pos, neg, vals, size, rep in rows:
        seen += size
        profiles += 1
        q, num = quotient(pos, neg, vals)
        if q is None:
            bad += size
            bad_profiles += 1
            if witness is None:
                witness = (pos, neg, vals, rep, num)
            continue
        if pos == (1,)*d and not neg:
            assert size == 1
            h = q
        negative_profiles += int(min(q) < 0)
        for i, v in enumerate(q):
            total[i] += size*v
    assert seen == order and h is not None and min(h) > 0
    print(label, "order", seen, "profiles", profiles, "nonpoly profiles/elements",
          (bad_profiles, bad), "polynomial profiles with negative coefficients",
          negative_profiles)
    if bad:
        import sympy as sp
        t = sp.symbols("t")
        pos, neg, vals, rep, num = witness
        print(" nonpoly witness:", rep, "positive/negative lengths:", pos, neg,
              "F(0)..F(2p+1):", vals)
        expr = sum(v*t**i for i, v in enumerate(num)) / (1-t*t)**(len(pos)+1)
        print(" reduced phi(g,t):", sp.factor(sp.cancel(expr)))
    else:
        assert all(v % order == 0 for v in total)
        avg = [v//order for v in total]
        print(" trivial multiplicities:", avg,
              "zeros (degree,h*):", [(i,h[i]) for i,v in enumerate(avg) if v == 0])

def even_rows(d):
    order = 2**d * factorial(d)
    for k in range(d+1):
        for pos in parts(k):
            vals = even_counts(len(pos), sum(j % 2 for j in pos))
            for neg in parts(d-k):
                z = centralizer(pos) * centralizer(neg)
                assert order % z == 0
                yield pos, neg, vals, order//z, (pos,neg)

for d in range(4,17,2):
    summarize("even-weight d="+str(d), d, 2**d*factorial(d), even_rows(d))

words = sorted({sum(((((a & x).bit_count() % 2) ^ b) << x) for x in range(8))
                for a,b in product(range(8),range(2))})
assert Counter(w.bit_count() for w in words) == {0:1, 4:14, 8:1}

def cycles(perm):
    seen = 0
    out = []
    for start in range(8):
        if seen & (1 << start):
            continue
        x, mask = start, 0
        while not (mask & (1 << x)):
            mask |= 1 << x
            x = perm[x]
        assert x == start
        seen |= mask
        out.append(mask)
    return out

groups, reps, permutations = Counter(), {}, set()
for a,b,c in product(range(1,8), repeat=3):
    lin = (0,a,b,a^b,c,a^c,b^c,a^b^c)
    if len(set(lin)) != 8:
        continue
    for shift in range(8):
        perm = tuple(v ^ shift for v in lin)
        permutations.add(perm)
        cyc = cycles(perm)
        constant_words = [w for w in words if all((w & u) in (0,u) for u in cyc)]
        for sign in words:
            pc = [u for u in cyc if (u & sign).bit_count() % 2 == 0]
            nc = [u for u in cyc if (u & sign).bit_count() % 2 == 1]
            negmask = sum(nc)
            weights = [0]*(len(pc)+1)
            for w in constant_words:
                if not (w & negmask):
                    weights[sum(bool(w & u) for u in pc)] += 1
            pos = tuple(sorted(u.bit_count() for u in pc))
            neg = tuple(sorted(u.bit_count() for u in nc))
            key = pos, neg, tuple(weights)
            groups[key] += 1
            reps.setdefault(key, (perm, sign, tuple(weights)))
assert len(permutations) == 1344
summarize("affine code d=8", 8, 21504,
          ((pos,neg,code_counts(w),size,reps[pos,neg,w])
           for (pos,neg,w),size in groups.items()))
```
