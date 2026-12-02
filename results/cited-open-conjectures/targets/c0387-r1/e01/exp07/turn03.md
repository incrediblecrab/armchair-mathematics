```python
from math import comb
from time import monotonic
from decimal import Decimal, localcontext, MAX_EMAX, Inexact

try:
    from gmpy2 import mpz
except ImportError:
    mpz = None

def count(w, k):
    q = 3*k
    if k <= 32:
        total = w[k]**3
        for a in range(k):
            p = q-a
            middle = sum(w[b]*w[p-b] for b in range(a+1, (p+1)//2))
            total += 3*w[a]*(w[a]*w[p-a] + 2*middle
                             + (0 if p%2 else w[p//2]**2))
        return total

    # Kronecker substitution: each radix digit of the square is one
    # coefficient of w(x)^2. The width bounds len(w)*max(w)^2 strictly.
    if mpz is not None:
        B = (2*max(w).bit_length() + len(w).bit_length() + 7)//8
        u = mpz(int.from_bytes(b''.join(v.to_bytes(B, 'little') for v in w), 'little'))
        digits = memoryview(int(u*u).to_bytes((2*q+1)*B, 'little'))
        return sum(v*int.from_bytes(digits[j*B:(j+1)*B], 'little')
                   for j,v in enumerate(reversed(w)))
    B = 2*len(str(max(w))) + len(str(len(w)))
    packed = ''.join(str(v).zfill(B) for v in reversed(w))
    with localcontext() as ctx:
        ctx.prec = 2*len(packed)
        ctx.Emax = MAX_EMAX
        ctx.traps[Inexact] = True
        u = Decimal(packed)
        digits = format(u*u, 'f')[-B*len(w):]
    return sum(v*int(digits[a*B:(a+1)*B]) for a,v in enumerate(w))

def run(r, n, deadline):
    d = 2+3*n*(3*r-2)
    s = d+1-r
    m = s//2
    qmax = 3*(m+1)
    F = [comb(a+r-1,r-1)**n for a in range(qmax+1)]
    R = [comb(a+2*r-1,2*r-1)**n for a in range(qmax+1)]
    L = []
    for k in range(m+2):
        if monotonic() >= deadline:
            return False
        q = 3*k
        w = [F[a]*R[q-a] for a in range(q+1)]
        L.append(count(w,k))
        if k == 33:
            assert L[-1] == sum(w[a]*sum(w[b]*w[q-a-b] for b in range(q-a+1))
                                for a in range(q+1))
    delta = [(-1)**j*comb(d+1,j) for j in range(m+2)]
    h = [sum(delta[j]*L[i-j] for j in range(i+1)) for i in range(m+2)]
    assert h[m+1] == h[s-m-1]  # unused Ehrhart count across the midpoint
    rem = h[:m+1]
    worst = (0,0)
    for j in range(m+1):
        g = rem[j]
        if g <= 0:
            print("NONPOSITIVE r,n,d,s,i,gamma_i:",r,n,d,s,j,g,flush=True)
            raise SystemExit
        e = h[j].bit_length() - g.bit_length()
        e -= (g << e) > h[j]
        worst = max(worst,(e,j))
        c = 1
        for a in range(1,m-j+1):
            c = c*(s-2*j-a+1)//a
            rem[j+a] -= c*g
    print("r,n,d,s,last_i:",r,n,d,s,m,
          "all positive; last gamma bit_length:",rem[m].bit_length(),
          "max floor(log2(h_i/gamma_i)), index:",worst,flush=True)
    return True

start = monotonic()
for r,n in [(2,32),(3,24),(45,1),(2,48),(12,6),(2,64),(5,20),
            (2,96),(3,55),(2,128),(65,2),(4,40),(2,160)]:
    if not run(r,n,start+260):
        print("budget reached; last incomplete pair excluded:",r,n,flush=True)
        break
```
