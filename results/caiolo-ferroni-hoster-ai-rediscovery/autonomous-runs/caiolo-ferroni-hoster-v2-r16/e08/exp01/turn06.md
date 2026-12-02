```python
from math import comb, factorial
from functools import cache
from fractions import Fraction as Q
from collections import defaultdict

@cache
def cuts(r):
    weights = {}
    for S in range(1 << (r-2)):
        if S & (S << 1):
            continue
        j = S.bit_count()
        T = S
        while True:
            weights.setdefault(T, [0]*((r+1)//2))[j] += (-1)**(j-T.bit_count())
            if not T:
                break
            T = (T-1)&S
    return weights

def certificate_rows(r):
    # Clear all denominators at once. All but the final prefix factor
    # depend only on u. The last is v+k or u+v+k.
    K = factorial(r)
    width = (K*(r+2)**(3*r)*8**r).bit_length()+2
    stride = 2*r+1
    U, V = 1<<width, 1<<(width*stride)
    mask = U-1
    m = (r+1)//2
    @cache
    def missing(used):
        value = 1
        for k in range(1,r):
            if not used & (1<<k):
                value = (value<<width)+k*value
        return value

    def times_pole(value, pole):
        b,k = pole
        return (value<<(width*stride)) + (value<<width if b else 0) + k*value

    by_p = {}
    for p in range(2,r):
        sums = defaultdict(lambda: [0]*m)
        for T,row in cuts(r).items():
            lo, const, used = 1,1,0
            for i in range(1,r):
                if i>=2 and T & (1<<(i-2)):
                    lo = i
                k = i-lo+1
                if lo <= p <= i:
                    assert not used & (1<<k)
                    used |= 1<<k
                else:
                    const *= k
            # There is no cut just before r.
            pole = (int(lo<=p),r-lo+1)
            assert K%const == 0
            val = missing(used)*(K//const)
            dest = sums[pole]
            for j,h in enumerate(row):
                if h:
                    dest[j] += h*val
        by_p[p] = sums

    rows = []
    for c in range(2,r):
        sums = defaultdict(lambda: [0]*m)
        for p in range(c,r):
            mult = comb(p-1,c-1)
            for pole,row in by_p[p].items():
                for j,h in enumerate(row):
                    sums[pole][j] += mult*h
        # N/D <- N/D + W/(v+k+b*u).
        numer = [0]*m
        den = 1
        for pole,W in sorted(sums.items()):
            numer = [times_pole(a,pole) + den*b for a,b in zip(numer,W)]
            den = times_pole(den,pole)
        for index in range(stride*(len(sums)+1)):
            row = []
            for j,z in enumerate(numer):
                digit = z & mask
                if 2*digit >= U:
                    digit -= U
                row.append(digit)
                numer[j] = (z-digit)>>width
            if any(row):
                rows.append((c,index%stride,index//stride,tuple(row)))
        assert not any(numer)
    return rows

def eval_int(g,z):
    a,b = z.as_integer_ratio()
    p = g[-1]
    bp = 1
    for v in reversed(g[:-1]):
        bp *= b
        p = -a*p+bp*v
    return p

def sign_at(rows,z):
    # Strictly signed constant term is needed for positive u,v including 0.
    sg = 0
    for c,i,j,g in rows:
        v = eval_int(g,z)
        if not v:
            if i==j==0:
                return 0
            continue
        d = 1 if v>0 else -1
        if sg and sg != d:
            return 0
        sg = d
    return sg

for r in (5,6,7,8,9,10,11,12,13,14,15):
    rows = certificate_rows(r)
    assert min(min(g) for c,i,j,g in rows) >= 0
    assert all(min(g)>0 for c,i,j,g in rows if i==j==0)
    # Search for a full sequence of strict alternating evaluations on G(-s).
    grid = sorted({Q(k,16)*Q(2)**e for e in range(-r-3,7) for k in range(16,32)}
                  | {Q(1,d) for d in range(1,201)} | {Q(2,3)})
    intervals = []
    last = 0
    for s in grid:
        sign = sign_at(rows,s)
        if sign and last == sign:
            intervals[-1][1].append(s)
        elif sign:
            intervals.append((sign,[s]))
        last = sign
    chosen = []
    for sign,zz in intervals:
        if sign == (-1)**(len(chosen)+1) and len(chosen)<(r-1)//2-1:
            chosen.append(min(zz,key=lambda q:(max(q.numerator,q.denominator),
                                                q.numerator+q.denominator)))
    print("r",r,"coefficient rows",len(rows),"s=-t separators",list(map(str,chosen)),
          "full certificate",len(chosen)==(r-1)//2-1,
          "sampled intervals",[(sg,str(Z[0]),str(Z[-1])) for sg,Z in intervals],flush=True)
```
