```python
from fractions import Fraction as Fr
from math import isqrt

# Unequal-order resonant seeds: P7 rooted at its midpoint, and D5 rooted
# at its degree-two vertex. Add s leaves at each root, grow a handle of t
# edges from each root, and join both tips to one new center. n=13+2(s+t).

def above(m, bits, s, t, seed, joined):
    # Positive definiteness at x=m/2^bits, by successive Schur complements.
    # seed=True uses the shared P7/D5 response; False uses a star with s leaves.
    if m <= 0:
        return False
    b = 2*bits
    q2 = 1 << b
    z = m*m
    if seed:
        if z <= 2*q2:
            return False
        prev = m*(z-2*q2)
        cur = z*z - (((s+4)*z) << b) + ((2*s+2) << (2*b))
    else:
        prev, cur = m, z-s*q2
    for _ in range(t):
        if cur <= 0:
            return False
        prev, cur = cur, m*cur - (prev << b)
    return cur > 0 and (not joined or m*cur > (prev << (b+1)))


def cut(test, lo, hi):
    assert not test(lo) and test(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if test(mid):
            hi = mid
        else:
            lo = mid
    return hi


def comet(n):
    # The paper's upper bound only chooses k and the initial search range.
    # Both eigenvalue enclosures below are certified by positive definiteness.
    P, k = max(((k-1)**(n-2*k-2), k) for k in range(3, (n-3)//2+1))
    bits = (P.bit_length()+1)//2+12
    D = 1 << bits
    center = isqrt((D*k)**2//(k-1))
    step = isqrt((D*D)//P)+2
    t = (n-2*k-3)//2
    cuts = []
    for joined in (False, True):
        pred = lambda m: above(m, bits, k, t, False, joined)
        width = 2*step
        while pred(center-width) or not pred(center+width):
            width *= 2
        cuts.append(cut(pred, center-width, center+width))
    r, R = cuts
    assert R-r > 1
    return k, bits, R-r-1, R-r+1


B = 12
Q = 1 << B
FINE = 1 << 640

def resonance_gap_lower(s, t):
    pred = lambda m: above(m, B, s, t, True, False)
    # This also checks r >= 2, the domain of monotonicity of p_j(x).
    m = cut(pred, 2*Q, 16*Q)
    lo = Fr(m-1, Q)

    # Perron vector with original core root normalized to 1. The two P3
    # arms have entries a,b,c; each decreases in r. D5 has exactly the
    # same core norm by equality of the rooted responses (or the identity below).
    b = 1/(lo*lo-2)
    a, c = (lo*lo-1)*b/lo, b/lo
    core = 1+s/lo**2+2*(a*a+b*b+c*c)
    assert core == 1+(s+1)/lo**2+(lo*b)**2+2*b*b

    # Normalize instead at the handle tip. Its inverse squared mass is
    # core(r)*p_t(r)^2 + sum_{j<t}p_j(r)^2. Upper-bound every p_j at m/Q.
    prev, cur, total = 0, 1, 0
    for _ in range(t):
        total = (total+cur*cur) << (2*B)
        prev, cur = cur, m*cur-(prev << (2*B))
    N = total*core.denominator + cur*cur*core.numerator
    L = core.denominator << (2*B*t)

    # Both branches have squared tip mass >= L/N. Compression implies
    # g(r+g) >= 2L/N. Round the resulting lower bound down to a dyadic.
    A = m*(FINE//Q)
    K = (isqrt(A*A+4*((2*L*FINE*FINE)//N))-A)//2
    assert K > 0 and K*(K+A)*N <= 2*L*FINE*FINE
    return K


results = []
comparators = {}
for n in range(21, 200, 2):
    k, bits, gl, gu = comparators[n] = comet(n)
    v = (n-13)//2
    for s in range(v+1):
        t = v-s
        K = resonance_gap_lower(s, t)
        ratio_lower = Fr(K*(1 << bits), FINE*gu)
        results.append((ratio_lower, n, s, t, k))

print("Tested configurations:", len(results),
      "orders:", len(comparators),
      "not excluded by mass certificate:", sum(row[0] <= 1 for row in results))
for low, high in [(21,49), (51,99), (101,149), (151,199)]:
    z, n, s, t, k = min(row for row in results if low <= row[1] <= high)
    print("order range:", (low,high), "uniform ratio lower bound:",
          (256*z.numerator//z.denominator), "/256",
          "weakest certificate at (n,s,t,comet k):", (n,s,t,k))

# Direct root isolation, independent of the compression estimate, for the
# weakest mass certificate and for every configuration it failed to exclude.
interesting = [min(results)] + [row for row in results if row[0] <= 1]
for z, n, s, t, k in dict.fromkeys(interesting):
    _, bits, gl, gu = comparators[n]
    D = 1 << bits
    roots = [cut(lambda m: above(m,bits,s,t,True,j), 2*D, 16*D)
             for j in (False, True)]
    diff = roots[1]-roots[0]
    print("Direct check (n,s,t,k):", (n,s,t,k),
          "grid denominator:", D, "resonance gap numerators:", (diff-1,diff+1),
          "comet gap numerators:", (gl,gu),
          "ratio interval:", (str(Fr(diff-1,gu)), str(Fr(diff+1,gl))))
```
