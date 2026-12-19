```python
from math import comb, expm1, log1p
from time import monotonic
import sys
sys.set_int_max_str_digits(0)

def crossing(f, guess, upper=None):
    """First nonnegative integer where f <= 0; its sign crosses strictly."""
    x = max(0, int(guess))
    if upper is not None:
        x = min(x, upper)
    v = f(x)
    if v == 0:
        return x, v
    step = 1
    if v > 0:
        lo = x
        while True:
            if upper is not None and lo == upper:
                return None
            hi = x + step if upper is None else min(upper, x + step)
            vh = f(hi)
            if vh == 0:
                return hi, vh
            if vh < 0:
                break
            lo = hi
            step *= 2
    else:
        hi, vh = x, v
        while hi:
            lo = max(0, x - step)
            vl = f(lo)
            if vl == 0:
                return lo, vl
            if vl > 0:
                break
            hi, vh = lo, vl
            step *= 2
        if hi == 0:
            return hi, vh
    while hi - lo > 1:
        mid = (hi + lo) // 2
        vm = f(mid)
        if vm == 0:
            return mid, vm
        if vm > 0:
            lo = mid
        else:
            hi, vh = mid, vm
    return hi, vh

def margins(g, D):
    # Orient so B=A+H, H>=0. The reversed last ratio must exceed 1,
    # hence H < W-d, regardless of dimension.
    a, b, c, d = g
    W = sum(g)
    u = 1 / expm1(log1p((D[0] - D[1]) / D[1]) / a)
    v = 1 / expm1(log1p((D[4] - D[3]) / D[3]) / d)
    def first(H):
        def eq(A):
            return D[1]*comb(A+H+W, a) - D[0]*comb(A+a, a)
        # Floating point only seeds an unbounded, exact integer search.
        return crossing(eq, (H+W-a)*u - (a+1)/2 + 1)
    def last(H):
        A, _ = first(H)
        return D[3]*comb(A+W, d) - D[4]*comb(A+H+d, d)
    # first(H)[0] is nondecreasing. At that margin, the reversed last
    # ratio strictly decreases with H, so an integer equality cannot be skipped.
    guess = ((W-d)*v - (W-a)*u + (a-d)/2) / (1+u+v)
    found = crossing(last, round(guess), W-d-1)
    if found is not None and found[1] == 0:
        H = found[0]
        A, err = first(H)
        if err == 0:
            return A, A+H

t0 = monotonic()
patterns = ordered = endpoints = three_ratios = full = 0
largest_endpoint = None
for W in range(4, 201, 2):
    for a in range(1, W-2, 2):
        for b in range(1, W-a-1, 2):
            for c in range(1, W-a-b, 2):
                d = W-a-b-c
                g = (a,b,c,d)
                rev = g[::-1]
                if g > rev:
                    continue
                patterns += 1
                y, z = a+b, W-d
                D = (a*y*z*W, a*b*(b+c)*(W-a), y*b*c*(c+d),
                     z*(b+c)*c*d, W*(W-a)*(c+d)*d)
                if any(D[i]**g[i+1] * D[i+2]**g[i] <= D[i+1]**(g[i]+g[i+1])
                       for i in range(3)):
                    continue
                ordered += 1
                pairs = set()
                for flipped in range(1 + (g != rev)):
                    m = margins(rev if flipped else g, D[::-1] if flipped else D)
                    if m is not None:
                        pairs.add(m[::-1] if flipped else m)
                assert len(pairs) <= 1
                for A, B in pairs:
                    endpoints += 1
                    n = A+B+W
                    ks = (A, A+a, A+y, A+z, A+W)
                    largest_endpoint = max(largest_endpoint or (0, (), 0, 0), (n,g,A,B))
                    eq = [D[i+1]*comb(n-ks[i],g[i]) == D[i]*comb(ks[i+1],g[i])
                          for i in range(4)]
                    assert eq[0] and eq[3]
                    three_ratios += sum(eq) >= 3
                    if all(eq):
                        full += 1
                        weights = [comb(n,k) for k in ks]
                        products = [h*w for h,w in zip(D,weights)]
                        M = [sum((-1)**k*w*(2*k-n)**j for k,w in zip(ks,weights))
                             for j in range(5)]
                        assert len(set(products)) == 1 and M[:4] == [0]*4
                        assert M[4] == (-1)**A * 16 * products[0]
                        print("FULL", n, ks, "product", products[0], "moments", M, flush=True)
    # Check cumulative gap count independently by reversal orbit counting.
    m = (W-4)//2
    pal = (m//2+1)*(m//2+2)//2
    assert patterns == (comb(m+4,4)+pal)//2
    if W % 20 == 0 or monotonic()-t0 > 195 or W == 200:
        print("through W", W, "patterns", patterns, "ordered", ordered,
              "endpoint pairs", endpoints, "at least three ratios", three_ratios,
              "full", full, "largest endpoint (n,g,A,B)", largest_endpoint, flush=True)
    if monotonic()-t0 > 195:
        break
```
