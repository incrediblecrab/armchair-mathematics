```python
from math import factorial
from itertools import accumulate
from time import monotonic

def gammas(limit):
    c = [0, 1]
    A = [None, [1]]
    choose = [[1]]
    for n in range(2, limit + 1):
        d = n - 2
        if d:
            row = choose[-1]
            choose.append([1] + [a+b for a,b in zip(row, row[1:])] + [1])
        c = [a + (n-1)*b for a,b in zip([0]+c, c+[0])]
        h = [0]*(d+1)
        diff = [0]*(d+2)
        for k in range(1, n):
            gap, w = n-k, c[k]
            for j, a in enumerate(A[k]):
                z = w*a
                h[j] += z
                if gap > 1:
                    diff[j+1] += z
                    diff[j+gap] -= z
        a = list(accumulate(diff))[:-1]
        A.append(a)
        h = [u+v for u,v in zip(h,a)]
        assert h == h[::-1] and h[0] == factorial(n-1)
        g = []
        for j in range(d//2 + 1):
            g.append(h[j] - sum(g[i]*choose[d-2*i][j-i] for i in range(j)))
        yield n, g

def sign_at(g, p, q):
    # Evaluate at -p/q. Reverse when needed so the Horner argument
    # has absolute value <= 1: rounding errors then total at most d.
    d = len(g)-1
    if p > q:
        p, q = q, p
        coefficients = g
        scale_sign = (-1)**d
    else:
        coefficients = reversed(g)
        scale_sign = 1
    v = 0
    if q & (q-1) == 0:
        shift = q.bit_length()-1
        for a in coefficients:
            v = a - ((p*v) >> shift)
    else:
        for a in coefficients:
            v = a - (p*v // q)
    if abs(v) <= d:
        # Exact homogeneous Horner evaluation for an ambiguous sign.
        coefficients = g if scale_sign == (-1)**d and False else None
        # The reversal is tracked by which iterator was used, not its sign.
        return None
    return scale_sign * (1 if v > 0 else -1)

def exact_sign(g, p, q):
    s = sign_at(g,p,q)
    if s is not None:
        return s
    v, power = g[-1], 1
    for a in reversed(g[:-1]):
        power *= q
        v = a*power-p*v
    return (v>0)-(v<0)

def grid_certificate(n, g):
    d = len(g)-1
    lo = min(0, g[0].bit_length()-g[1].bit_length())-3
    hi = max(0, g[-2].bit_length()-g[-1].bit_length())+3
    for attempt in range(5):
        old, changes, probes = 1, 0, 0
        for e in range(lo-attempt, hi+attempt+1):
            target = max(1, (2*n)//(20+e*e))
            m = (1 << (target-1).bit_length()) << attempt
            q = m << max(0, -e)
            for j in range(m):
                p = (m+j) << max(0, e)
                s = exact_sign(g,p,q)
                probes += 1
                if s:
                    changes += s != old
                    old = s
        changes += old != (-1)**d
        assert changes <= d
        if changes == d:
            # d disjoint sign changes imply square-freeness and d distinct
            # negative roots. The Sturm chain has at most d+1 entries,
            # forcing its endpoint variations to be exactly (d,0).
            return changes, probes, attempt
    return changes, probes, attempt

start = monotonic()
last, max_attempt = 0, 0
for n, g in gammas(600):
    if n < 9:
        continue
    if n == 9:
        assert g == [40320,2055688,10985234,7418160]
    assert len(g)-1 == (n-2)//2 and min(g)>0
    count, probes, attempt = grid_certificate(n,g)
    if count != len(g)-1:
        print("Unresolved n",n,"sign changes",count,"degree",len(g)-1,
              "Gamma ascending",g,flush=True)
        break
    last, max_attempt = n, max(max_attempt,attempt)
    if n in (10,11,12) or n%50 == 0:
        print("n",n,"V(-inf),V(0)",(count,0),"probes",probes,
              "seconds",round(monotonic()-start,1),flush=True)
        if n <= 12:
            print("Gamma ascending",g,flush=True)
    if monotonic()-start > 240:
        break
print("Consecutive exact certifications: 9 through",last,
      "; maximum grid refinement",max_attempt,flush=True)
```
