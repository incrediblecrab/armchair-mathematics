```python
from functools import cache
from itertools import accumulate
from math import factorial
from time import monotonic

N, E, U = range(3)

@cache
def W(k, a, i):
    if not 0 <= i <= a:
        return 0
    if a == 0:
        return 1
    return (k+i)*W(k, a-1, i) + W(k, a-1, i-1)

@cache
def H(a, b, s):
    if a > b:
        return H(b, a, s)
    r = a+b+int(s != U)
    if r == 0:
        return (1,)
    assert s != N or a+b > 0
    # Compute the low half of (1-x)H, then use Proposition 2.5(ii).
    L = (r-1)//2 + 1
    delta = [0]*L
    for i in range(a+1):
        for j in range(b+1):
            p1 = W(1,a,i)*W(1,b,j)
            if s == U:
                counts = ((U,p1),)
            else:
                p2 = W(2,a,i)*W(2,b,j)
                p0 = W(0,a,i)*W(0,b,j) if s == N else 0
                counts = ((N,p0),(E,p2-p0),(U,p1-p0))
            for t, n in counts:
                d = r-i-j-int(t != U)
                if not n or not d:
                    continue
                z = n if d % 2 else -n
                h = H(i,j,t)
                m = min(len(h), L)
                both = max(0, m if m+d+1 <= L else L-d-1)
                for k in range(both):
                    v = z*h[k]
                    delta[k] += v
                    delta[k+d+1] -= v
                for k in range(both,m):
                    delta[k] += z*h[k]
    low = tuple(accumulate(delta))
    assert min(low) > 0
    m = factorial(a)*factorial(b)
    e = (a+1)*(b+1)*m
    assert low[0] == (e-m,e,m)[s]
    return low + (low[-2::-1] if r % 2 else low[::-1])

def certify(h):
    # d//2 distinct roots in (-1,0) suffice by reciprocity and parity.
    # Every sign change below is between exact evaluations at dyadic rationals.
    d = len(h)-1
    need = d//2
    tail = h[-2::-1]
    def sgn(v):
        return (v > 0) - (v < 0)
    @cache
    def sign_at(u, e):
        # x = -u/2^e, |x| <= 1. Rounding each Horner step to an integer
        # incurs at most d absolute error in total. Resolve ambiguity exactly.
        v = h[-1]
        for c in tail:
            v = c - ((u*v) >> e)
        if abs(v) > d:
            return sgn(v)
        v = h[-1]
        for k, c in enumerate(tail,1):
            v = (c << (e*k)) - u*v
        return sgn(v)
    emax = 2 + max(b.bit_length()-a.bit_length() for a,b in zip(h,h[1:]))
    for refinement in (1,2,4,8):
        prev = sgn(sum(h[::2])-sum(h[1::2]))
        changes = 0
        for e in range(emax):
            m = (refinement*d + (e+1)**2-1)//(e+1)**2
            q = (m-1).bit_length()
            pieces = 1 << q
            for u in range(2*pieces-1, pieces-1, -1):
                shift = (u & -u).bit_length()-1
                sig = sign_at(u >> shift, e+1+q-shift)
                if sig:
                    changes += bool(prev and sig != prev)
                    prev = sig
        changes += bool(prev and prev != sgn(h[0]))
        assert changes <= need
        if changes == need:
            return changes, refinement
    return changes, None

assert H(2,2,N) == (32,479,1058,479,32)
assert H(2,6,N) == (28800,3640770,58826660,266902075,432828010,
                     266902075,58826660,3640770,28800)

start = monotonic()
total = 0
max_refinement = 0
for a in range(2,26):
    limit = max(50-a, 64 if a <= 8 else 0, {2:200,3:128,4:96,5:80}.get(a,0))
    done = 0
    for b in range(a, limit+1):
        if monotonic()-start > 260:
            print("Time cap. Last row:", a, "consecutive b tested:", done,
                  "total certified:", total, flush=True)
            raise SystemExit
        h = H(a,b,N)
        changes, refinement = certify(h)
        if refinement is None:
            print("Unresolved, NOT a counterexample:", (a,b), changes,
                  "sign changes on (-1,0); H ascending =", h, flush=True)
            raise SystemExit
        max_refinement = max(refinement,max_refinement)
        total += 1
        done += 1
        if (a,b) in ((2,100),(2,160),(2,200),(3,128),(25,25)):
            print("Sample", (a,b), "degree", len(h)-1, "disjoint sign changes",
                  changes, "on (-1,0); all roots simple and negative", flush=True)
    print("Certified row a =", a, "all b from", a, "through", limit, flush=True)
print("Total certified:", total, "maximum grid refinement:", max_refinement)
```
