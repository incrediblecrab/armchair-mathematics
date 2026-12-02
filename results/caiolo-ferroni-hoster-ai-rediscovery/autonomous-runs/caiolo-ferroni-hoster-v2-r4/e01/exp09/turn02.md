```python
from functools import cache
from math import comb, factorial
from time import monotonic

@cache
def R(n, l, m):
    if not 0 <= m <= n:
        return 0
    if n == 0:
        return 1
    return (l + m)*R(n-1, l, m) + R(n-1, l, m-1)

@cache
def blocks(P, Q, c):
    z = [0]*(c + min(P, Q) + 1)
    for l in range(c+1):
        s = R(c, 0, l)
        if s:
            for m in range(min(P, Q)+1):
                z[l+m] += s*factorial(m)*R(P,l,m)*R(Q,l,m)
    return tuple((k,v) for k,v in enumerate(z) if v)

def evaluator(N):
    # H(1) <= 2^(n-2) times the number of maximal chains (Thm 4.9).
    # At s blocks, at most binom(s,2) covers are possible. Thus this
    # base exceeds every individual coefficient for n <= N.
    bits = (factorial(N)*factorial(N-1)).bit_length()
    mask = (1 << bits)-1

    @cache
    def value(p,q,c):
        if p > q:
            return value(q,p,c)
        n = p+q+c
        if n == 1:
            return 1
        by_gap = [0]*n
        for i in range(p+1):
            for j in range(q+1):
                scale = comb(p,i)*comb(q,j)
                for k,v in blocks(p-i,q-j,c):
                    d = n-i-j-k
                    if d:
                        by_gap[d] += (scale*v)*value(i,j,k)
        # Evaluate (F*)^{-1} H* = (zeta^rev)^sgn at x=2^bits,
        # clearing the single geometric-series denominator x-1.
        num = (-1)**(n-1) * (mask << ((n-1)*bits))
        for d in range(1,n):
            v = by_gap[d]
            term = (v << ((d+1)*bits)) - v
            num += term if d % 2 else -term
        h, rem = divmod(num,mask)
        assert rem == 0 and h > 0
        return h

    def polynomial(a,b):
        assert a+b <= N
        v = value(a,b,0)
        h = []
        while v:
            h.append(v & mask)
            v >>= bits
        assert len(h) == a+b-1 and h == h[::-1] and min(h) > 0
        assert h[0] == sum((-1)**(a-k)*R(a,0,k)*factorial(k-1)*k**b
                           for k in range(1,a+1))
        return h
    return polynomial

def sign_at(f,k,j):
    # Sign at -k/2^j, 0 <= k <= 2^j. Rounding each Horner step
    # to an integer causes total absolute error at most deg(f).
    z = f[-1]
    for c in reversed(f[:-1]):
        z = c - ((k*z) >> j)
    if abs(z) <= len(f):
        z, e = f[-1], 0
        for c in reversed(f[:-1]):
            e += j
            z = (c << e)-k*z
    return (z > 0)-(z < 0)

def certify(h):
    d = len(h)-1
    f = h
    if d % 2:
        f = [h[0]]
        for c in h[1:-1]:
            f.append(c-f[-1])
        assert f[-1] == h[-1]
    assert f == f[::-1] and min(f) > 0
    # Enestrom-Kakeya bounds the modulus below by min(f_i/f_{i+1}).
    J = max(1, max(v.bit_length()-u.bit_length()+2 for u,v in zip(f,f[1:])))
    for density in (1,4,16):
        previous = sign_at(f,1,0)
        if not previous:
            break
        changes = 0
        for j in range(J):
            # Dyadics ranging from just below 2^-j down to 2^(-j-1).
            target = max(1, (density*d)//((1+j)**2))
            e = (target-1).bit_length()
            m = 1 << e
            for k in range(2*m-1,m-1,-1):
                s = sign_at(f,k,j+1+e)
                if s:
                    changes += s != previous
                    previous = s
        changes += previous != 1  # positive constant term
        if changes == d//2:
            # Distinct roots in (-1,0), their reciprocals, and -1 if odd.
            # Sturm's variation difference is d, forcing endpoints (d,0).
            return d,d,0
    import sympy as sp
    x = sp.Symbol("x")
    f = sp.Poly.from_list(h[::-1],x,domain=sp.QQ).sqf_part()
    seq = f.sturm()
    signs = [1 if g.LC() > 0 else -1 for g in seq]
    minus = [s*(-1)**g.degree() for s,g in zip(signs,seq)]
    V = lambda s: sum(a != b for a,b in zip(s,s[1:]))
    return f.degree(), V(minus), V(signs)

def run():
    start = monotonic()
    seen = set()
    for N, rows in [
        (131, [(3,128)]),
        (74, [(4,70),(5,65),(6,60),(7,55),(8,52)]),
        (54, [(a,54-a) for a in range(3,28)]),
    ]:
        H = evaluator(N)
        for a,end in rows:
            completed = []
            for b in range(a,end+1):
                if (a,b) in seen:
                    continue
                h = H(a,b)
                if (a,b) == (3,3):
                    assert h == [31,481,1075,481,31]
                ds,vm,vp = certify(h)
                if vm-vp < ds:
                    print("WITNESS", (a,b), "H ascending", h,
                          "sqfree degree,V-,V+", (ds,vm,vp), flush=True)
                    return
                if ds != len(h)-1:
                    print("repeated roots", (a,b), (ds,vm,vp), flush=True)
                seen.add((a,b))
                completed.append(b)
                if (a == 3 and b % 20 == 0) or (a == b and a >= 18):
                    print("checkpoint", (a,b), "H(0)",h[0], "sqfree degree,V-,V+",
                          (ds,vm,vp), "seconds", round(monotonic()-start,1), flush=True)
                if monotonic()-start > 260:
                    print("time stop; certified",len(seen),"last row through",(a,b),flush=True)
                    return
            if completed:
                print("certified row",a,min(completed),max(completed),
                      "running total",len(seen),flush=True)
    print("total distinct graphs certified",len(seen),flush=True)

run()
```
