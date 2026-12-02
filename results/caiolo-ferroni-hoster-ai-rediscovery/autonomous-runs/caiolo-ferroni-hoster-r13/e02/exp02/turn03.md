```python
from functools import cache
from math import comb, prod

# Keep codim A=2 but allow every codim B>=3. Write
# V=C + X + B' + D (direct sum), A=C+X, B=C+B', dim D=delta.
# Then dim B'=2-delta, n=c+x+2, and codim B=x+delta.
@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1) + (1 << k)*gaussian(n-1, k)

def subflat_terms(c, x, b, delta, maxrank):
    # Project W first modulo C, then modulo X. The final image L in B'+D
    # has dimension ell and meets B' in dimension h. The middle image
    # meets X in J of dimension j; its graph map L -> X/J has rank v
    # on L intersect B'. Finally i=dim(W intersect C).
    for ell in range(min(b+delta, maxrank)+1):
        for h in range(max(0, ell-delta), min(ell, b)+1):
            images = (gaussian(b, h)*gaussian(delta, ell-h)
                      << ((b-h)*(ell-h)))
            for j in range(min(x, maxrank-ell)+1):
                XJ = 1 << (x-j)
                choices = images*gaussian(x, j)*XJ**(ell-h)
                for v in range(min(h, x-j)+1):
                    maps = gaussian(h, v)*prod(XJ-(1 << e) for e in range(v))
                    for i in range(min(c, maxrank-ell-j)+1):
                        w, aW, bW = i+j+ell, i+j, i+h-v
                        if w and (max(aW, bW) == w or
                                  (aW == bW == w-1 and i < aW)):
                            continue
                        mult = choices*maps*gaussian(c, i) << ((c-i)*(j+ell))
                        yield (w, aW, bW, i), mult

@cache
def invD(t):
    w, a, b, c = t
    if w == 0:
        return (1,)
    out = [0]*(w+1)
    for s, m in subflat_terms(c, a-c, b-c, w-a-b+c, w-1):
        d = w-s[0]
        for j, v in enumerate(invD(s)):
            k = m*v if d % 2 else -m*v
            for e in range(d+1):
                out[j+e] += k
    assert out == out[::-1]
    return tuple(out)

@cache
def gamma_piece(r, t):
    # H*=D^{-1}A as in turn 2. Combine the two contributions from
    # each proper flat before changing from the monomial to gamma basis.
    R = r-1
    d = r-t[0]
    row = [0]*r
    for j, v in enumerate(invD(t)):
        for e in range(d):
            row[j+e] += v if d % 2 else -v
    g = []
    for i in range(R//2+1):
        v = row[i]
        g.append(v)
        for e in range(R-2*i+1):
            row[i+e] -= v*comb(R-2*i, e)
    assert not any(row)
    return tuple(g)

@cache
def gamma_grid(r, delta, c, x):
    g = [0]*((r-1)//2+1)
    for t, m in subflat_terms(c, x, 2-delta, delta, r-1):
        for j, v in enumerate(gamma_piece(r, t)):
            g[j] += m*v
    return tuple(g)

assert gamma_grid(9, 0, 5, 3) == (14415525755505,203241346259851,627499585317671,
                                     424978906433820,30217794912945)
assert gamma_grid(9, 1, 6, 2) == (16476395492025,225678099793302,682597586625006,
                                     457104089385460,32371982820900)

seps = {9: [(0,1),(1,5),(2,3),(4,1)],
        11: [(0,1),(1,8),(1,3),(1,1),(4,1)]}

@cache
def tests(r, delta, c, x):
    g = gamma_grid(r, delta, c, x)
    h = len(g)-1
    return tuple((-1)**k*sum(a*(-p)**j*q**(h-j) for j,a in enumerate(g))
                 for k,(p,q) in enumerate(seps[r])) + (g[-1],)

# In C0=2^c, X0=2^x each subspace multiplicity extends to a rational
# polynomial of separate degrees <=R: the C0 degree is i+j+ell, the X0
# degree j+ell-h+v. For impossible i>c or j>x the Gaussian factor
# vanishes, agreeing with the omitted count (even in the graph factors,
# the only denominators are constants). Newton interpolation is exact.
def newton_sign_numerators(vals):
    # Differences on the geometric grid y,2y,4y,...: after k steps the
    # first entry is the kth divided difference times a positive constant.
    out = []
    for k in range(len(vals)):
        out.append(vals[0])
        vals = [hi-(1 << k)*lo for lo,hi in zip(vals, vals[1:])]
    return out

for r in (9, 11):
    R = r-1
    for delta in (0, 1):
        negative = zero = positive = 0
        constants = []
        first_negative = None
        anchors = [(c0, r-2-c0) for c0 in range(r-4+delta)]
        for c0, x0 in anchors:
            for k in range(len(seps[r])+1):
                rows = [newton_sign_numerators(
                            [tests(r,delta,c0+i,x0+j)[k] for j in range(R+1)])
                        for i in range(R+1)]
                for j, col in enumerate(zip(*rows)):
                    for i, v in enumerate(newton_sign_numerators(col)):
                        if i == j == 0:
                            constants.append(v)
                        negative += v < 0
                        zero += v == 0
                        positive += v > 0
                        if v < 0 and first_negative is None:
                            first_negative = (c0, x0, k, i, j, v)
        # On integer dimensions above each anchor, every tensor Newton
        # basis value is nonnegative: either a grid factor is zero, or
        # all factors are positive. The constant term is always present.
        print("r,delta", (r,delta), "anchors", anchors,
              "signed Newton counts (-,0,+)", (negative,zero,positive),
              "minimum constant", min(constants), "first negative", first_negative,
              flush=True)
```
