```python
from math import isqrt

# Seek a short, optimizer-free certificate for the same component screen.
# No bound on the number of degree-two marks and no previous rank results.
Q, E, K = 10**8, 102, 52
Ds = range(3, 106)
lo = {d: isqrt(Q*Q//d) for d in range(2, 106)}
x = {d: max(0, lo[2]-lo[d]-1) for d in lo}
def ceildiv(a, b):
    return -((-a)//b)

def prices(j):
    p = {3: j*Q//1000}
    assert Q*p[3] <= x[3]**2
    for d in range(4, 106):
        p[d] = min(2*x[3]*x[d]//Q-p[3],
                   (2*x[4]*x[d]-x[4]**2)//Q)
    return p

def types(d, allow_marks, every_a):
    for b in range(1+int(allow_marks)):
        c = d-b
        if not (2 <= c <= 104) or (c == 2 and not b):
            continue
        X = lo[2]+1-lo[d]
        B = ceildiv(c*X**2+b*(Q-lo[d])**2, Q)
        aa = range(c+1) if every_a else sorted({0, 1, 2, min(3,c), c})
        for a in aa:
            # E times the component's distributed forest-rank + misses weight.
            Ew = E*a//(a+1) if a < 3 else E+(a-3)*(c-2)
            yield c, a, B, E*a//2-Ew-E*b

def evaluate(j, percent, local):
    p, L = prices(j), Q*percent//100
    out, worst, free_ok = {}, None, True
    for d in Ds:
        for c, a, B, Ez in local[d]:
            V = E*(B-a*p[d])+L*Ez
            if c == 2:
                free_ok &= V <= 0
            else:
                u = ceildiv(V, c-2)
                worst = u if worst is None else max(worst, u)
        if free_ok:
            out[d] = worst-(Q-L)*d-L*K
    return out

local = {d: list(types(d, True, False)) for d in Ds}
grid = {(j,s): evaluate(j,s,local)
        for j in range(-10,17) for s in range(20,56)}
remaining, chosen = set(Ds), []
while remaining:
    def score(key):
        good = [grid[key][d] for d in remaining
                if d in grid[key] and grid[key][d] <= 0]
        return len(good), -max(good, default=10**30)
    key = max(grid, key=score)
    covered = {d for d in remaining if grid[key].get(d, 1) <= 0}
    if not covered:
        break
    chosen.append(key)
    remaining -= covered
print("uncovered Delta:", sorted(remaining), "price pairs (j, percent):", chosen)

def intervals(values):
    ranges = []
    for d in sorted(values):
        if ranges and ranges[-1][1]+1 == d:
            ranges[-1][1] = d
        else:
            ranges.append([d,d])
    return ranges

for marked in (False, True):
    # Recheck the selected certificates for EVERY direct degree a,
    # and explicitly verify EVERY stub-price pair using integer arithmetic.
    full = {d: list(types(d, marked, True)) for d in Ds}
    bounds = {}
    for key in chosen:
        p = prices(key[0])
        assert all(Q*(p[i]+p[j]) <= 2*x[i]*x[j] for i in Ds for j in Ds)
        bounds[key] = evaluate(*key, full)
    covered = {d for d in Ds if any(v.get(d,1) <= 0 for v in bounds.values())}
    print("optional marks" if marked else "leafless",
          "certified Delta:", intervals(covered))
    if covered:
        winner = {d: min((v[d],key) for key,v in bounds.items() if d in v)
                  for d in covered}
        for key in chosen:
            use = [d for d in covered if winner[d][1] == key]
            if use:
                print(" pair",key,"Delta",intervals(use),
                      "worst (upper numerator, Delta)",max((winner[d][0],d) for d in use))
        print(" Delta 8,9,10 numerators:",[winner.get(d) for d in (8,9,10)])
```
