```python
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
from math import factorial
from time import monotonic

def sturm(g, precision):
    # Every lower/upper endpoint is an exact rational with denominator a power
    # of ten. Round outwards on each operation; never infer a sign at zero.
    down = Context(prec=precision, rounding=ROUND_FLOOR)
    up = Context(prec=precision, rounding=ROUND_CEILING)
    one, zero = Decimal(1), Decimal(0)

    def monic(p):
        p = list(map(Decimal, p))
        return ([down.divide(v, p[-1]) for v in p],
                [up.divide(v, p[-1]) for v in p])

    m = len(g)-1
    al, ah = monic(g)
    bl, bh = monic([i*g[i] for i in range(1, m+1)])
    if min(al+bl) <= 0:
        return None
    degrees = [m, m-1]
    while len(bl) > 1:
        ql = down.subtract(al[-2], bh[-2])
        qh = up.subtract(ah[-2], bl[-2])
        if ql < 0:
            return None
        lo, hi = [], []
        for j in range(len(bl)-1):
            # -rem(a,b) = (t+q)b-a for consecutive-degree monic a,b.
            l = down.fma(ql, bl[j], down.subtract(bl[j-1] if j else zero, ah[j]))
            h = up.fma(qh, bh[j], up.subtract(bh[j-1] if j else zero, al[j]))
            if l <= 0:
                return None
            lo.append(l)
            hi.append(h)
        degrees.append(len(lo)-1)
        il, ih = down.divide(one, hi[-1]), up.divide(one, lo[-1])
        al, ah = bl, bh
        bl = [down.multiply(v, il) for v in lo[:-1]] + [one]
        bh = [up.multiply(v, ih) for v in hi[:-1]] + [one]
    return degrees[0], sum((a-b) % 2 for a,b in zip(degrees,degrees[1:])), 0

start = monotonic()
N = 680
C = [[1]]
for i in range(N):
    prev = C[-1]
    C.append([1] + [a+b for a,b in zip(prev,prev[1:])] + [1])

# Theorem 4.1, with Q_k symmetric in degree parameter k-1:
# store only its lower half and multiply each symmetric pair just once.
Q = [None, [1]]
c = [0,1]
last = 521
precision = 160
for n in range(2,N+1):
    c = [0]+[c[k-1]+((n-1)*c[k] if k<n else 0) for k in range(1,n+1)]
    L = [0]*n
    L[0] = c[1]  # Q_1=1, Q_2=0; Q_k(0)=0 for k>1.
    for k in range(3,n):
        s, row = c[k], Q[k]
        for j in range(1,k//2):
            z = s*row[j]
            L[j] += z
            L[k-1-j] += z
        if k%2:
            L[k//2] += s*row[k//2]
    q = [0]
    for j in range(1,(n-1)//2+1):
        q.append(q[-1] + L[j-1] - L[n-1-j])
    Q.append(q)
    qfull = q + (q[-2::-1] if n%2 else q[::-1])
    p = [a+b for a,b in zip(qfull[:-1], L[:-1])]
    assert p == p[::-1] and p[0] == factorial(n-1)
    if n < 521 and n not in (8,9):
        continue
    D = n-2
    g = []
    for j in range(D//2+1):
        g.append(p[j]-sum(v*C[D-2*i][j-i] for i,v in enumerate(g)))
    assert min(g) > 0
    if n == 8:
        assert g == [5040,147518,416724,85680]
        continue
    if n == 9:
        assert g == [40320,2055688,10985234,7418160]
        print("K9 signs: G(-1), 8^3 G(-1/8), G(0):",
              sum((-1)**i*v for i,v in enumerate(g)),
              sum((-1)**i*v*8**(3-i) for i,v in enumerate(g)), g[0], flush=True)
        continue
    while precision <= 2560:
        result = sturm(g,precision)
        if result is not None:
            break
        precision *= 2
    if result is None:
        print("Unresolved interval, not a deficient exact count: n =", n, flush=True)
        break
    assert result == (D//2, D//2, 0)
    last = n
    if n in (521,522,N) or n%20 == 0:
        print("n,sqfdeg,Vminus,Vzero:",n,*result,"precision:",precision,
              "seconds:",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 228:
        break
print("Consecutive certified range including previous runs: 9 through",last)
```
