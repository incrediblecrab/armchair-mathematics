```python
from math import isqrt
from sympy import primerange

Q = 1_000_000_007

def signed_binomial_row(s):
    v = 1
    for k in range(2*s + 1):
        yield v
        v = -v * (2*s-k) // (k+1)

def fold(row, s, L):
    c = [0]*L
    j = (-s) % L
    for v in row:
        c[j] += v
        j += 1
        if j == L:
            j = 0
    return c

def edges(c, s):
    m = len(c)//2
    B = [-v if (s+a) & 1 else v for a, v in enumerate(c[:m+1])]
    return [B[a]-B[a+1] for a in range(m)] + [2*B[m]]

def audit(p, L, lo, hi, A=None):
    n, h, m = p+3, (p+3)//2, L//2
    assert 4*n <= L*L <= 16*n and L == 2*m+1
    prev, curr = fold(lo, h-1, L), fold(hi, h, L)
    u, v = edges(prev, h-1), edges(curr, h)
    # Check the whole edge transition against independently folded rows.
    Tv = ([u[0]+u[1]]
          + [u[a-1]+2*u[a]+u[a+1] for a in range(1, m)]
          + [2*u[m-1]+2*u[m]])
    assert Tv == v and min(u) > 0 and min(v) > 0
    # In order of increasing a, are the two-row edge slopes strictly decreasing?
    positive = sum(u[a]*v[a+1] > u[a+1]*v[a] for a in range(m))
    assert positive == m
    if A is not None:
        D = tuple(2*sum(c[a] for a in A) for c in (curr, prev))
        print("p,L,A", p, L, A, "positive adjacent minors", positive,
              "integer D_n,D_(n-2) mod", Q, tuple(z % Q for z in D),
              "integer zeros", tuple(z == 0 for z in D), flush=True)
    return positive

p = next(p for p in primerange(8193, 9000) if p % 30 == 1)
n, h = p+3, (p+3)//2
Ls = range((isqrt(4*n-1)+1) | 1, isqrt(16*n)+1, 2)
lo, hi = list(signed_binomial_row(h-1)), list(signed_binomial_row(h))
print("first eligible prime", p, "periods", len(Ls), "period endpoints", Ls[0], Ls[-1],
      "strictly positive adjacent minors", sum(audit(p,L,lo,hi) for L in Ls),
      flush=True)

for p, L, A in [(39901,741,(206,289,294,324)),
                (63601,767,(50,128,301,306)),
                (74611,903,(193,263,395,412))]:
    h = (p+3)//2
    audit(p, L, signed_binomial_row(h-1), signed_binomial_row(h), A)
```
