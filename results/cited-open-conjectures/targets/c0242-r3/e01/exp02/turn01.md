```python
from math import comb, perm
from collections import Counter

def t(r):
    return r * (r + 1)

# Check the reduction against the paper's centered moments, including the
# fourth moment needed to distinguish deficit exactly four from a larger one.
for m in range(8, 24):
    for r in range(1, m):
        u, v = comb(2*m, m+r), comb(2*m, m+r+1)
        D = u-v
        assert r*r*u - (r+1)**2*v == D*(t(r)-m)
        assert r**4*u - (r+1)**4*v == D*(t(r)**2+(1-2*m)*t(r)-m)
        if r+1 < m:
            w = comb(2*m, m+r+2)
            assert (v-w)*(2*r+1)*(m+r+2) == D*(2*r+3)*(m-r)

def search(max_span):
    counts = Counter()
    largest = (0,)
    smallest_margin = None
    first_hits = []
    for span in range(6, max_span+1, 2):
        for g in range(3, span-2, 2):
            h = span-g
            counts["gap pairs"] += 1
            for b in range(g+1, (3*span-2)//2+1):
                a, c = b-g, b+h
                x = 2*b+1
                A, B = g*(x-g), h*(x+h)
                L, U = x*B, (2*a+1)*(A+B)
                if L <= U:
                    # Equivalent to 2*h*(x+h) <= (x-2*g)*(x-g);
                    # once false for the search, feasibility cannot return.
                    break
                counts["below first-ratio limit"] += 1
                def residual(m):
                    return L*perm(m-a, g) - U*perm(m+b+1, g)
                lo = max(c+1, 4097)
                f = residual(lo)
                if f > 0:
                    counts["root below allowed m"] += 1
                    continue
                counts["bracketed roots"] += 1
                if f:
                    # Product of the g factors exceeds 1-A/m, since
                    # sum_{i=a}^{b-1}(2*i+2)=A.
                    hi = max(lo+1, (A*L+L-U-1)//(L-U))
                    assert residual(hi) > 0
                    while hi-lo > 1:
                        mid = (lo+hi)//2
                        if residual(mid) < 0:
                            lo = mid
                        else:
                            hi = mid
                    m = hi
                    largest = max(largest, (m, a, b, c))
                    for z in (lo, hi):
                        num, den = abs(residual(z)), U*perm(z+b+1, g)
                        if smallest_margin is None or num*smallest_margin[1] < smallest_margin[0]*den:
                            from math import gcd
                            d = gcd(num, den)
                            smallest_margin = (num//d, den//d, z, a, b, c)
                else:
                    m = lo
                if residual(m):
                    continue
                counts["integer first roots"] += 1
                second = ((2*c+1)*(A+B)*perm(m-b,h)
                          - x*A*perm(m+c+1,h))
                first_hits.append((m,a,b,c,(second>0)-(second<0)))
                if second == 0:
                    counts["simultaneous hits"] += 1
                    print("COUNTEREXAMPLE (n,a,b,c) =", (2*m,a,b,c),
                          "absolute centered fourth moment / D_b =", 2*A*B, flush=True)
    print("Maximum span:", max_span, "counts:", dict(counts))
    print("Largest first-root upper endpoint (m,a,b,c):", largest)
    print("Smallest relative first-ratio error (numerator,denominator,m,a,b,c):",
          smallest_margin)
    print("Integer first roots (m,a,b,c,second residual sign):", first_hits[:30])

search(128)
```
