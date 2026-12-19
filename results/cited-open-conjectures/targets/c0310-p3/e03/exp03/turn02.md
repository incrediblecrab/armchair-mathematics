```python
from math import factorial, prod

cases = [(r, s) for r in (12, 16, 20) for s in (r+5, r+9)]
degree = {(r, s): r*(s+r-1) for r, s in cases}
values = {case: [] for case in cases}

def entry(n, t):
    return prod(h + (n+1-h)*t for h in range(1, n+1))

def solid_values(t, active):
    top = max(r for r, s in active)
    lo = min(s for r, s in active)
    hi = max(s+2*(r-1) for r, s in active)
    older = dict.fromkeys(range(lo, hi+2), 1)
    prev = {n: entry(n, t) for n in range(lo, hi+1)}
    for h in range(2, top+1):
        lo = min(s for r, s in active if r >= h)
        hi = max(s+2*(r-h) for r, s in active if r >= h)
        curr = {}
        for u in range(lo, hi+1):
            v, rem = divmod(prev[u]*prev[u+2] - prev[u+1]**2, older[u+2])
            assert rem == 0
            curr[u] = v
        for r, s in active:
            if r == h:
                values[r, s].append(curr[s])
        older, prev = prev, curr

def interpolate(vals):
    # Newton coefficients in the falling-factorial basis, then monomials.
    diff = vals[:]
    newton = []
    fact = 1
    while diff:
        a, rem = divmod(diff[0], fact)
        assert rem == 0
        newton.append(a)
        fact *= len(newton)
        diff = [y-x for x, y in zip(diff, diff[1:])]
    p = [newton[-1]]
    for j in range(len(newton)-2, -1, -1):
        p = ([newton[j]-j*p[0]]
             + [p[i-1]-j*p[i] for i in range(1, len(p))]
             + [p[-1]])
    return p

def direct_det(r, s, t):
    c = [entry(n, t) for n in range(s, s+2*r-1)]
    a = [c[i:i+r] for i in range(r)]
    den = sign = 1
    for k in range(r-1):
        pivot = next((i for i in range(k, r) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k+1, r):
            for j in range(k+1, r):
                a[i][j], rem = divmod(a[k][k]*a[i][j]-a[i][k]*a[k][j], den)
                assert rem == 0
        den = a[k][k]
    return sign*a[-1][-1]

print("r s S | coefficient counts (+,0,-) | strict rises to midpoint | "
      "interior minimum indices | floor(d1/d0) | midpoint mod 1000000007", flush=True)
for t in range(max(degree.values())+1):
    active = [case for case in cases if degree[case] >= t]
    solid_values(t, active)
    for r, s in active:
        S = degree[r, s]
        if t != S:
            continue
        d = interpolate(values[r, s])
        endpoint = prod(factorial(s+j)*factorial(j) for j in range(r))
        assert len(d) == S+1 and d[0] == d[-1] == endpoint and d == d[::-1]
        check = 0
        for a in reversed(d):
            check = -2*check+a
        assert check == direct_det(r, s, -2)
        signs = (sum(a > 0 for a in d), d.count(0), sum(a < 0 for a in d))
        rises = sum(d[k] < d[k+1] for k in range(S//2))
        inner_min = min(d[1:-1])
        print(r, s, S, signs, rises, [k for k in range(1, S) if d[k] == inner_min],
              d[1]//d[0], d[S//2] % 1000000007, flush=True)
        if signs[2]:
            k = next(k for k, a in enumerate(d) if a < 0)
            print("COUNTEREXAMPLE: I =", tuple(range(r)), "J =", tuple(range(s, s+r)),
                  "exponents (a,b) =", (S-k, k), "coefficient =", d[k], flush=True)
```
