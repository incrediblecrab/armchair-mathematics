```python
from fractions import Fraction as Q
from functools import cache

def residuals(b, h, a, c, R):
    z = 2 / Q(R)
    L = b ** (h + 1)
    n = 2 * ((L - 1) // (b - 1)) + a + c

    @cache
    def node(k, t):
        # (pivot, reduced RHS, energy already eliminated below this vertex)
        if k == -1:
            return z + 1, 1, 0
        if k == 0:
            children = [(t, -1, 0)]
            d = t + 1
        else:
            cap = b ** k
            q, r = divmod(t, cap)
            children = [(q, k-1, cap), (int(r != 0), k-1, r),
                        (b-q-int(r != 0), k-1, 0)]
            d = b + 1
        p, g, s = z + d, 2 - d, 0
        for m, j, u in children:
            if m:
                P, G, S = node(j, u)
                w = m / P
                p -= w
                g += w * G
                s += m * S + w * G**2
        return p, g, s

    def join(t, u):
        p, g, s = node(h, t)
        P, G, S = node(h, u)
        return s + S + G**2/P + (g + G/P)**2/(p - 1/P) - (n-1)

    return join(a, c), join(L, a+c-L)

def separate(b, h, a, c):
    L = b ** (h + 1)
    assert 0 < a < L and 0 < c < L and a+c >= L and a % b == 0
    n = 2 * ((L-1) // (b-1)) + a+c
    lo, hi = Q(0), Q(1 << ((2*h+3)*(n-1)).bit_length())
    for _ in range(160):
        R = (lo + hi) / 2
        ft, fc = residuals(b, h, a, c, R)
        if ft * fc < 0:
            return n, R, ft, fc
        if ft == fc == 0:
            raise ArithmeticError(("common exact radius", b,h,a,c,R))
        if min(ft, fc) >= 0:
            hi = R
        else:
            lo = R
    raise ArithmeticError(("not separated", b,h,a,c,lo,hi))

def run():
    cases = [(3,1,6,6)]
    for b in (2,3,4,5,8,16,64):
        for h in range(1, (7 if b <= 5 else 5) + 1):
            L = b ** (h+1)
            cases.append((b,h,L-b,L-1))

    for i, args in enumerate(cases):
        n, R, ft, fc = separate(*args)
        win = ft > 0
        print(args, "n", n, "rho(T) < R < rho(C)" if win else "rho(C) < R < rho(T)",
              "R", R, flush=True)
        if i < 2 or win or args[:2] == (3,1):
            print("  z =", 2/R, " F_T =", ft, " F_C =", fc, flush=True)
        if win:
            break

run()
```
