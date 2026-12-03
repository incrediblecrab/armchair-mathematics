```python
from collections import Counter
from functools import cache
from math import comb

def signed_scan(m, full=False):
    k, n = m, 3*m
    a, b, c = m+1, m, m-1
    L, R = k*(3*m-2), k*(3*m+2)
    U = k*comb(n, 2) + b + 2*c
    D = U if full else R

    @cache
    def monomial(parts):
        # q-multinomial(n;parts) * product(f_r for r in parts).
        # Factor exponents are for (1-t^s); all divisions are by series units.
        ex = Counter({1: -n})
        for i in range(1, n+1):
            ex[k*i] += 1
        for r in parts:
            for i in range(r):
                ex[k*i+1] += 1
                ex[k*(i+1)] -= 1
        p = [1] + [0]*D
        for s, power in ex.items():
            if s > D:
                continue
            for _ in range(max(power, 0)):
                for d in range(D, s-1, -1):
                    p[d] -= p[d-s]
            for _ in range(max(-power, 0)):
                for d in range(s, D+1):
                    p[d] += p[d-s]
        return p

    # Expand all three (4.2) factors, including the inner factor of T*.
    # Only monomials of the symmetric row source can be grouped by sorted parts.
    weights = Counter()
    for u in range(c+1):
        for v in range(c-u+1):
            j = c-u-v
            for i in range(b+v+1):
                parts = tuple(sorted((a+u+i, b+v-i, j)))
                s = (u>0) + (v>0) + (i>0)
                for h in range(s+1):
                    weights[parts, u+v+i-s+h] += (-1)**(s-h)*comb(s,h)

    out = [0]*(D+1)
    for (parts, shift), mult in weights.items():
        if mult:
            p = monomial(parts)
            for d in range(shift, D+1):
                out[d] += mult*p[d-shift]
    window = out[L:R+1]
    result = dict(m=m, window=(L,R), at_target=out[3*m*k+k//2],
                  minimum=min(window), nonpositive=sum(x<=0 for x in window),
                  increasing=all(x<y for x,y in zip(window, window[1:])))
    if full:
        nz = [d for d,x in enumerate(out) if x]
        result.update(support=(nz[0],nz[-1]), top=out[nz[-1]],
                      nonpositive_in_support=sum(x<=0 for x in out[nz[0]:nz[-1]+1]))
    if m == 3:
        result["window_coefficients"] = window
    monomial.cache_clear()
    return result

for m in range(3, 17):
    print(signed_scan(m, full=(m<=8)), flush=True)
```
