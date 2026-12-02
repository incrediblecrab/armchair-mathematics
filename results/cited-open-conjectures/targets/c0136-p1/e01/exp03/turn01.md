```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod

@cache
def w(d):
    return prod(range(1, 2*d + 2, 2))

def canon(ds):
    return tuple(sorted(ds))

# H_g(A) = 24^g g! prod_i (2a_i+1)!! <prod_i tau_{a_i}>_g.
@cache
def H(g, A):
    n = len(A)
    assert n and g >= 0 and sum(A) == 3*g - 3 + n
    if g == 0:
        return factorial(n-3) * prod(w(b) for b in A) // prod(factorial(b) for b in A)
    if n == 1:
        return w(A[0])
    a, T = A[0], A[1:]
    if a == 1:
        return 3 * (2*g - 2 + len(T)) * H(g, T)

    ans = 0
    for b, count in Counter(T).items():
        if a + b == 0:
            continue
        j = T.index(b)
        merged = canon(T[:j] + T[j+1:] + (a+b-1,))
        ans += count * (2*b+1) * H(g, merged)
    if a < 2:
        return ans

    for r in range(a-1):
        s = a-2-r
        ans += 12*g * H(g-1, canon(T + (r,s)))

    # Fix the last labeled mark on the right, removing DVV's split factor 1/2.
    groups = tuple(Counter(T[:-1]).items())
    for counts in product(*(range(c+1) for _, c in groups)):
        L = tuple(b for (b,c), k in zip(groups, counts) for _ in range(k))
        R = tuple(b for (b,c), k in zip(groups, counts) for _ in range(c-k)) + T[-1:]
        mult = prod(comb(c,k) for (_,c), k in zip(groups, counts))
        for r in range(a-1):
            h, rem = divmod(r + sum(L) + 2 - len(L), 3)
            if rem or not 0 <= h <= g:
                continue
            s = a-2-r
            ans += (mult * comb(g,h) * H(h, canon(L+(r,)))
                    * H(g-h, canon(R+(s,))))
    return ans

def search():
    g, p = 24, 17
    for n in (4, 5, 6):
        for small in combinations_with_replacement(range(8, 11), n-1):
            last = 3*g - 3 + n - sum(small)
            if last < small[-1]:
                continue
            A = small + (last,)
            I = Fraction(H(g,A), 24**g * factorial(g) * prod(map(w,A)))
            scaled = p**3 * I
            assert scaled.denominator % p
            residue = scaled.numerator * pow(scaled.denominator, -1, p) % p
            print(f"A={A}, 17^3 I mod 17={residue}", flush=True)
            if residue:
                print("I =", I)
                print("denominator / 17^3 =", I.denominator // p**3)
                return
search()
```
