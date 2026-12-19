```python
from math import prod
from sympy import primerange

def b(m):
    r = 3*m - (1 if m % 2 == 0 else 2)
    return (r*r-1)//24

primes = list(primerange(2, 50))
for s in range(1, 9):
    G = 1 << s
    checks = []
    for m in range(13, 2*G+1):
        bins = (b(m)+G)//(G+1)
        u, v = divmod(m, bins)
        pairs = bins*u*(u-1)//2 + v*u
        checks.append((m, pairs-G//2))
    print("s", s, "bin exceptions", [m for m,e in checks if e<=0],
          "min positive surplus", min((e for _,e in checks if e>0), default=None))
    for even in (False, True):
        # T=q/d is a sign period; on any j full factors of T the
        # projections of roots occupy at most 2^j classes.
        d = 2 if even else 1
        L = max(1000001, 8*prod(primes[1:s]) if even else prod(primes[1:s+1]))
        remaining = []
        for m in range(13, 2*G+1):
            # For t the product of the j largest factors, t^s >= (q/d)^j.
            # Root span >= t*floor((m-1)/2^j), but its square <= q*(b(m)-1).
            if not any((L**(2*j-s))*(((m-1)//(1<<j))**(2*s))
                       > (d**(2*j))*((b(m)-1)**s)
                       for j in range((s+1)//2, s+1)):
                remaining.append(m)
        print(" ", "even" if even else "odd", "q lower bound", L,
              "remaining m range", (min(remaining),max(remaining)) if remaining else None,
              "count", len(remaining),
              "degenerate |M| bound", 4*(b(max(remaining))-1)+2*G if remaining else 0)
```
