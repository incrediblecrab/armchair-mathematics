```python
from functools import cache
from itertools import accumulate
from math import factorial
from time import monotonic

N, E, U = range(3)

@cache
def W(k, n):
    if n == 0:
        return (1,)
    p = W(k, n-1)
    return tuple((k+i)*v + u for i, (v, u) in
                 enumerate(zip(p+(0,), (0,)+p)))

@cache
def H(a, b, s):
    if a > b:
        return H(b, a, s)
    r = a+b+int(s != U)
    if r == 0:
        return (1,)
    assert s != N or a+b > 0
    # Low coefficients of (1-x)H; the source term (1-x)(-x)^r
    # is above this range. Recover the high half by Proposition 2.5(ii).
    L = (r+1)//2
    delta = [0]*L
    wa = [W(k,a) for k in range(3)]
    wb = [W(k,b) for k in range(3)]
    for i in range(a+1):
        for j in range(b+1):
            p1 = wa[1][i]*wb[1][j]
            if s == U:
                counts = ((U,p1),)
            else:
                p0 = wa[0][i]*wb[0][j] if s == N else 0
                counts = ((N,p0),(E,wa[2][i]*wb[2][j]-p0),(U,p1-p0))
            for t, n in counts:
                d = r-i-j-int(t != U)
                if not n or not d:
                    continue
                z = n if d % 2 else -n
                h = H(i,j,t)
                m = min(L,len(h))
                split = max(0,min(m,L-d-1))
                for k in range(split):
                    v = z*h[k]
                    delta[k] += v
                    delta[k+d+1] -= v
                for k in range(split,m):
                    delta[k] += z*h[k]
    low = tuple(accumulate(delta))
    u = factorial(a)*factorial(b)
    e = u*(a+1)*(b+1)
    assert low[0] == (e-u,e,u)[s] and min(low) > 0
    return low + low[:r//2][::-1]

def certify(h):
    d = len(h)-1
    tail = h[-2::-1]
    @cache
    def sign(u,e):
        # At x=-u/2^e in [-1,0], integer-rounded Horner has error <= d.
        v = h[-1]
        for c in tail:
            v = c - ((u*v) >> e)
        if abs(v) <= d:
            v = h[-1]
            for k,c in enumerate(tail,1):
                v = (c << (e*k)) - u*v
        return (v > 0) - (v < 0)

    emax = 3 + max(v.bit_length()-u.bit_length() for u,v in zip(h,h[1:]))
    for refinement in (1,2,4,8):
        prev = sign(1,0)
        changes = 0
        for e in range(emax):
            m = (refinement*d-1)//(e+1)**2+1
            q = (m-1).bit_length()
            for u in range(2**(q+1)-1, 2**q-1, -1):
                t = (u & -u).bit_length()-1
                sig = sign(u >> t,e+q+1-t)
                if sig:
                    changes += (prev == -sig)
                    prev = sig
        changes += (prev == -1)  # positive constant term
        if changes == d//2:
            return True
    return False

assert H(2,2,N) == (32,479,1058,479,32)
assert H(2,6,N) == (28800,3640770,58826660,266902075,432828010,
                     266902075,58826660,3640770,28800)

start = monotonic()
total = 0
for a in range(2,26):
    limit = max(50-a, {2:200,3:128,4:96,5:80,6:64,7:64,8:64}.get(a,0))
    for b in range(a,limit+1):
        if monotonic()-start > 240:
            print("Time cap; row", a, "completed through", b-1,
                  "; total certified", total, flush=True)
            raise SystemExit
        h = H(a,b,N)
        if not certify(h):
            print("Unresolved dyadic grid (not a counterexample):", a,b, flush=True)
            raise SystemExit
        total += 1
        if (a,b) in ((2,100),(2,150),(2,200),(3,128),(25,25)):
            print((a,b), "degree", a+b, "certified sign changes on (-1,0):",
                  (a+b)//2, flush=True)
    print("All simple negative roots: a =",a,"and",a,"<= b <=",limit,
          "; cumulative",total, flush=True)
```
