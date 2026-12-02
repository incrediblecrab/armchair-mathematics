```python
from functools import cache
from math import comb, factorial
from time import monotonic

@cache
def R(n,l,m):
    if not 0 <= m <= n:
        return 0
    if n == 0:
        return 1
    return (l+m)*R(n-1,l,m) + R(n-1,l,m-1)

@cache
def mixed(P,Q,c):
    out = [0]*(c+min(P,Q)+1)
    for l in range(c+1):
        for m in range(min(P,Q)+1):
            out[l+m] += R(c,0,l)*factorial(m)*R(P,l,m)*R(Q,l,m)
    return [(k,v) for k,v in enumerate(out) if v]

def make_H(N):
    # At s blocks there are at most binom(s,2) covers. By Thm 4.9,
    # H(1) <= 2^(n-2) times the number of maximal chains, hence < N!^2.
    bits = (factorial(N)**2).bit_length()
    mask = (1 << bits)-1

    @cache
    def val(p,q,c):
        if p > q:
            return val(q,p,c)
        n = p+q+c
        if n == 1:
            return 1
        gaps = [0]*n
        for i in range(p+1):
            for j in range(q+1):
                u = comb(p,i)*comb(q,j)
                for k,v in mixed(p-i,q-j,c):
                    d = n-i-j-k
                    if d:
                        gaps[d] += u*v*val(i,j,k)
        # Evaluate (F*)^{-1} H* = (zeta^rev)^sgn at x=2^bits.
        num = (-1)**(n-1)*(mask << (bits*(n-1)))
        for d in range(1,n):
            v = gaps[d]
            term = (v << ((d+1)*bits))-v
            num += term if d%2 else -term
        res, rem = divmod(num,mask)
        assert not rem and res > 0
        return res

    def H(a,b):
        assert a+b <= N
        v = val(a,b,0)
        h = []
        while v:
            h.append(v & mask)
            v >>= bits
        assert len(h) == a+b-1 and h == h[::-1] and min(h) > 0
        assert h[0] == sum((-1)**(a-k)*R(a,0,k)*factorial(k-1)*k**b
                           for k in range(1,a+1))
        return h
    return H

def sign(f,k,j):
    # Horner at -k/2^j in [-1,0]. Each rounded step adds <1 error.
    z = f[-1]
    for c in reversed(f[:-1]):
        z = c-((k*z) >> j)
    if abs(z) <= len(f):
        z, e = f[-1], 0
        for c in reversed(f[:-1]):
            e += j
            z = (c << e)-k*z
    return (z>0)-(z<0)

def certify(h):
    d = len(h)-1
    f = h
    if d%2:
        f = [h[0]]
        for c in h[1:-1]:
            f.append(c-f[-1])
        assert f[-1] == h[-1]
    J = max(1,max(v.bit_length()-u.bit_length()+2 for u,v in zip(h,h[1:])))
    for density in (1,4,16):
        prev = sign(f,1,0)
        changes = 0
        for j in range(J+2):
            e = (max(1,d*density//(1+j)**2)-1).bit_length()
            for k in range((2<<e)-1,(1<<e)-1,-1):
                s = sign(f,k,j+1+e)
                if s:
                    changes += bool(prev and prev != s)
                    prev = s
        changes += prev == -1
        if changes == d//2:
            # One root per sign change in (-1,0), one reciprocal per
            # root, and the deflated -1 if odd: all d are simple.
            return True
    return False

def run():
    start = monotonic()
    count = 0
    for N, rows in [(183,[(3,180)]),(98,[(4,94),(5,90),(6,84)])]:
        H = make_H(N)
        for a,end in rows:
            for b in range(a,end+1):
                h = H(a,b)
                if (a,b) == (3,3):
                    assert h == [31,481,1075,481,31]
                if not certify(h):
                    import sympy as sp
                    x = sp.Symbol("x")
                    P = sp.Poly.from_list(h[::-1],x,domain=sp.ZZ)
                    S = P.sqf_part()
                    nr = len(S.intervals())
                    if nr < S.degree():
                        print("NONREAL",a,b,"H ascending",h,"sqfree degree",S.degree(),
                              "real roots",nr,flush=True)
                        return
                    print("certified by isolation",a,b,"sqfree degree",S.degree(),flush=True)
                count += 1
                if b%20 == 0 or b == end:
                    print("row",a,"certified through",b,"H(0)",h[0],"degree",len(h)-1,
                          "elapsed",round(monotonic()-start,1),flush=True)
                if monotonic()-start > 260:
                    print("time stop",count,"last",(a,b),flush=True)
                    return
    print("graphs certified in this run",count,flush=True)

run()
```
