```python
from math import isqrt
from decimal import Decimal, localcontext

# Every pair (l,u) encloses the true value in [l/D,u/D].
D = 1 << 320
Rfloor = (3*D + isqrt(5*D*D)) // 2

def ceildiv(a, b):
    return -(-a // b)

def normalized(n, k):
    # P_{n,k} / (binom(n,k)^2 (n-k)!), using the supplied finite sum.
    m = n-k
    assert 0 <= m <= k
    tl = tu = sl = su = D
    for h in range(m):
        p = (2*k+2*h)*(2*k+2*h+1)*(m-h)
        q = (h+1)*(2*k+h)*(k+h+1)**2
        tl, tu = tl*p//q, ceildiv(tu*p, q)
        if h % 2 == 0:
            sl, su = sl-tu, su-tl
            if tu <= 2 and h+1 < m:
                # The last term was negative. The remaining alternating
                # tail is in [0,tu/D]: the term ratio at index i is
                # <= 4m/((i+1)*2k) <= 2/(i+1), hence <= 1 for i>=1.
                su += tu
                break
        else:
            sl, su = sl+tl, su+tu
    assert 0 < sl <= su
    return sl, su

def tail(n, J):
    first = (n+1)//2
    s = [normalized(n,k) for k in range(first,n+1)]
    a = []
    for k in range(first+1,n):
        i, m = k-first, n-k
        p, q = D*(k+1)**2*(m+1), k*k*m
        a.append((p*s[i][0]**2 // (q*s[i-1][1]*s[i+1][1]),
                  ceildiv(p*s[i][1]**2, q*s[i-1][0]*s[i+1][0])))
    base = first+1
    left = first+J+2  # common target through J+1; right endpoint ratio is infinite
    print("n", n, "target", (left,n-1), flush=True)
    for j in range(J+2):
        for i,(l,u) in enumerate(a):
            if l <= D:
                raise ArithmeticError(("rho not certified >1", n, base+i, j, l, u, D))
        if j >= J-1:
            start = left-base
            i = min(range(start,len(a)), key=lambda t:a[t][0])
            l,u = a[i]
            assert all(t == i or u < a[t][0] for t in range(start,len(a)))
            M = (10**12*l)//D
            assert M == (10**12*u)//D
            below = []
            for t in range(start,len(a)):
                v,w = a[t]
                if w <= Rfloor:
                    below.append(base+t)
                else:
                    assert v > Rfloor
            contiguous = not below or below[-1]-below[0]+1 == len(below)
            print("  depth", j, "unique_argmin", base+i, "floor(1e12*min)", M,
                  "below_R", len(below), "span", (below[0],below[-1]) if below else None,
                  "contiguous", contiguous, flush=True)
            if not below:
                return
        if j == J+1:
            return

        # rho'_k = (rho_k-1)^2 times the two neighboring factors
        # rho/(rho-1), each decreasing in its positive argument rho>1.
        b = []
        for i in range(1,len(a)):
            l,u = a[i]
            vl,vu = a[i-1]
            pn, pd = vu, vu-D
            qn, qd = vl, vl-D
            if i+1 < len(a):
                wl,wu = a[i+1]
                pn, pd = pn*wu, pd*(wu-D)
                qn, qd = qn*wl, qd*(wl-D)
            # At k=n-1 the missing factor is exactly 1 (zero padding).
            b.append(((l-D)**2*pn // (D*pd), ceildiv((u-D)**2*qn,D*qd)))
        a, base = b, base+1

tail(401,6)
with localcontext() as ctx:
    ctx.prec = 70
    c = 3 + 2*Decimal(2).sqrt()
    logR = ((3+Decimal(5).sqrt())/2).ln()
    for J in range(7,13):
        # Decimal selects the two integer inputs only; all tests are exact.
        n = int(1 + c*(1<<J)/logR)
        print("predicted depth", J, "straddling rows", n, n+1, flush=True)
        for t in (n,n+1):
            tail(t,J)
```
