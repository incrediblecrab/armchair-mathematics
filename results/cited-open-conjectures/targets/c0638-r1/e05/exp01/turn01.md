```python
from math import comb, factorial, isqrt, lcm
from time import monotonic
from sympy.external.gmpy import MPZ as Z

start = monotonic()

def one(n, j):
    # u[m] = (m!)^2 [z^m] e^z K_jj, with sites lambda_i-i+1.
    # (q!)^2 [z^q] K_jj = (-1)^(q-j) binom(2q-1,q-j).
    # In the differential equation for K_jj, conjugating by e^z
    # replaces theta=z*d/dz by X=theta-z.
    u = [Z(0)] * (n + 1)
    u[j] = Z(1)
    w1, w2, w3 = Z(j), Z(j*j), Z((2*j-1)*j*j)
    for m in range(j+1, n+1):
        m2 = m*m
        w3 = m2*(w3-4*w2-2*w1)//(m-j)
        w2 = (w3+m2*w2)//(m+j-1)
        w1 = (w2+m2*w1)//m
        u[m] = (w1+m2*u[m-1])//m
    return u

def weights(n):
    D = Z(1)
    for h in range(1, n+2):
        D = Z(lcm(int(D), h))
    D *= D
    c = Z(1)
    squares = []
    for q in range(n+1):
        squares.append(c*c)
        c = c*(n-q)//(q+1)
    return D, squares

def joint_sum(n, j, left, mid, right, D, squares):
    # Returns n! times the FIXED-n sum of two-site probabilities.
    # Write J_a=J_a(2 sqrt(z)). For b>j,
    # K_jb=sqrt(z)*(J_j J_{b-1}-J_{j-1} J_b)/(b-j).
    # Sum K_jj K_bb - K_jb^2 before extraction, by linearity.
    # Terms b>n-j-1 vanish in the extracted minor.
    #
    # At h=q-j, r=2q+1, the scaled coefficients tracked here are
    # C = D [x^h](1-x)^r
    # A = D [x^h](1-x)^r*(-log(1-x))
    # F = D [x^h](1-x)^(2q)*Li_2(x)
    # H = D [x^h](1-x)^(2q-1)*Li_2(x).
    # Li_2(x)=sum_{d>=1} x^d/d^2 supplies the CD denominators.
    C, A, F, H = D, Z(0), Z(0), Z(0)
    total = Z(0)
    for q in range(j, n-j+1):
        h, r, m = q-j, 2*q+1, n-q
        cp = -(r-h)*C//(h+1)
        cm = -h*C//(r-h+1)
        ap = (C-(r-h)*A)//(h+1)
        am = (cm-h*A)//(r-h+1)
        fp = (ap-(r-1-h)*F)//(h+1)
        fm = (A-h*F)//(r-h)
        # tail = D (q!)^2 [z^q] sum_{b>j} K_bb.
        tail = -C*h*(r-h)*(r-1-h)//(r*(r-1)*(r-2))
        u = mid[m]
        v = mid[m-1]
        m2 = m*m
        # J_j^2 = K_jj-K_{j+1,j+1}; sqrt(z) J_{j-1}J_j = theta K_jj.
        term = (u*tail + 2*q*(m*u-m2*v)*H
                - m2*((v-right[m-1])*fp + (left[m-1]-v)*F))
        total += squares[q]*term
        C, A, F, H = cp-2*C+cm, ap-2*A+am, fp-2*F+fm, fp-F
    value, rem = divmod(total, D)
    assert rem == 0 and value >= 0, (n, j, "joint extraction")
    return value

def small_check():
    # Independent RSK growth computes f^lambda, including shapes with
    # more than one occupied site above j (multiplicity matters).
    n = 15
    shapes = {(): 1}
    for _ in range(n):
        nxt = {}
        for shape, dim in shapes.items():
            for i in range(len(shape)+1):
                if i and i < len(shape) and shape[i-1] == shape[i]:
                    continue
                new = (shape+(1,) if i == len(shape) else
                       shape[:i]+(shape[i]+1,)+shape[i+1:])
                nxt[new] = nxt.get(new, 0) + dim
        shapes = nxt
    D, squares = weights(n)
    for j in range(2, 8):
        rows = [one(n, a) for a in (j-1, j, j+1)]
        single = pairs = 0
        for shape, dim in shapes.items():
            X = [v-i for i, v in enumerate(shape)]
            if j in X:
                single += dim*dim
                pairs += dim*dim*sum(b > j for b in X)
        assert rows[1][n] == single
        assert joint_sum(n, j, *rows, D, squares) == pairs
    print("RSK one-site and summed two-site checks passed at n=15", flush=True)

def enclosure(num, den):
    # Returns (a,b,e) meaning [a*10^e,b*10^e), using integers only.
    if num == 0:
        return (0, 1, -30)
    assert num > 0 and den > 0
    e = 0
    while num < den:
        num *= 10
        e -= 1
    while num >= 10*den:
        den *= 10
        e += 1
    a = int(num*10**17//den)
    return a, a+1, e-17

def scan(n, begin=None, end=None):
    s = isqrt(n)
    assert s*s == n
    lo = next(k for k in range(2*s+1, n+1) if (k-2*s)**6 > 6**6*n)
    hi = 1+isqrt(15*n)
    first, last = max(lo, begin or lo), min(hi, end or hi)
    print("n, requested band, scanning:", n, (lo, hi), (first, last), flush=True)
    D, squares = weights(n)
    fact2 = Z(factorial(n))**2
    left, mid = one(n, first-1), one(n, first)
    best = absbest = correction = prev = None
    decreases = 0
    overlaps = []
    for k in range(first, last+1):
        right = one(n, k+1)
        B = joint_sum(n, k, left, mid, right, D, squares)
        lower = max(Z(0), mid[n]-B)
        num, den = lower*lower-left[n]*right[n], lower*lower
        if num <= 0:
            overlaps.append(k)
        else:
            if best is None or num*best[2] < best[1]*den:
                best = (k, num, den)
            if absbest is None or num < absbest[1]:
                absbest = (k, num)
            if prev is not None and num*prev[1] < prev[0]*den:
                decreases += 1
            prev = (num, den)
        if correction is None or B*correction[2] > correction[1]*mid[n]:
            correction = (k, B, mid[n])
        left, mid = mid, right
        if k == last or (n == 4096 and
                         ((k-first+1) % 16 == 0 or monotonic()-start > 260)):
            print("through", k, "overlaps", overlaps,
                  "weakest relative (k, interval)", None if best is None else
                  (best[0], enclosure(best[1], best[2])),
                  "weakest absolute", None if absbest is None else
                  (absbest[0], enclosure(absbest[1], fact2)),
                  "largest sum_pair/U", (correction[0], enclosure(*correction[1:])),
                  "successive relative decreases", decreases,
                  "elapsed seconds", round(monotonic()-start, 1), flush=True)
            if monotonic()-start > 260 and k < last:
                print("resume at", n, k+1, flush=True)
                break

small_check()
scan(1024)
scan(4096)
```
