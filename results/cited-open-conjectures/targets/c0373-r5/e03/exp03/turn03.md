```python
from math import comb, factorial

def ceildiv(a, b):
    return -((-a) // b)

def normalized_tail(n, r, D, crosscheck):
    # Enclose D*P[n,n-r]/C_r, where C_r = binom(n,r)^2*r!.
    # The alternating sum's first term is C_r. Every successive
    # magnitude ratio is < 2*r/k < 1, since (2*l)*(2*l+1) < 4*(l+1)^2.
    k = n-r
    assert 2*r < k
    lo = hi = term_lo = term_hi = D
    for s in range(1, r+1):
        l = k+s-1
        u = (n-l)*(2*l)*(2*l+1)
        v = (l+1)**2*s*(l+k)
        term_lo = term_lo*u//v
        term_hi = ceildiv(term_hi*u, v)
        if s % 2:
            lo, hi = lo-term_hi, hi-term_lo
        else:
            lo, hi = lo+term_lo, hi+term_hi
        if s < r and term_hi <= 2:
            if s % 2:
                hi += term_hi
            else:
                lo -= term_hi
            break
    if crosscheck:
        C = comb(n, r)**2 * factorial(r)
        total = term = C
        for s in range(1, r+1):
            l = k+s-1
            term, rem = divmod(term*(n-l)*(2*l)*(2*l+1), (l+1)**2*s*(l+k))
            assert rem == 0
            total += -term if s % 2 else term
        assert lo*C <= D*total <= hi*C
    assert 0 < lo <= hi
    return lo, hi

def run(h):
    d = 1 << h
    n = d*d
    D = 1 << (h*(h+1)//2 + 12*h + 180)
    A = [normalized_tail(n, r, D, h in (10, 11)) for r in range(d-h, d+h+1)]
    m = []
    for i in range(1, len(A)-1):
        r = d-h+i
        # C_(r-1)*C_(r+1)/C_r^2 = u/v.
        u, v = r*(n-r)**2, (r+1)*(n-r+1)**2
        l, U = A[i]
        m.append((D-ceildiv(D*u*A[i-1][1]*A[i+1][1], v*l*l),
                  D-D*u*A[i-1][0]*A[i+1][0]//(v*U*U)))

    central = []
    for j in range(h):
        for i, (l, U) in enumerate(m):
            if not (0 < l <= U < D):
                print("uncertified margin at (n,k,L depth)", n, n-(d-h+j+1+i), j+1,
                      "certified negative?", U < 0, flush=True)
                raise ArithmeticError
        central.append(m[len(m)//2])
        nxt = []
        for i in range(1, len(m)-1):
            l, U = m[i]
            # m' = 1 - ((1-m)/m)^2 * m_left * m_right.
            nxt.append((D-ceildiv((D-l)**2*m[i-1][1]*m[i+1][1], D*l*l),
                        D-(D-U)**2*m[i-1][0]*m[i+1][0]//(D*U*U)))
        m = nxt

    T = 10**12
    eta = []
    for (l,U), (v,V) in zip(central, central[1:]):
        p, q = l*(2*D-l), U*(2*D-U)
        # Exact enclosing floors for T*d*eta, eta = 1 - m'/(m*(2-m)).
        eta.append((T*d*(p-V*D)//p, T*d*(q-v*D)//q))
    assert eta[0][0] > max(hi for lo,hi in eta[1:])
    assert eta[0][1] < T*d
    def floor_pair(pair, scale):
        return tuple(v*scale//D for v in pair)
    stats = (floor_pair(central[0], T*d), floor_pair(central[-1], T), eta[0])
    assert all(lo == hi for lo,hi in stats), (h, stats)
    stats = tuple(lo for lo,hi in stats)
    if h == 10:
        assert stats[1] == 393620412320
    return stats

hs = list(range(10, 65)) + [80, 96, 128]
for h in hs:
    result = run(h)
    if h in (10, 11, 12, 16, 24, 32, 48, 64, 80, 96, 128):
        print("h", h, "exact floors 10^12 * (d*m0, m_final, d*max_eta)", result,
              "eta argmax depth 0", flush=True)
print("Certified every positive-depth entry in each target cone:",
      sum(h*h for h in hs), "entries for h=10..64,80,96,128.", flush=True)
```
