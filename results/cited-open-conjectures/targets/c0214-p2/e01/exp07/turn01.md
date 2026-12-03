```python
from math import comb, factorial, prod
from fractions import Fraction
from itertools import accumulate

def minor_data(r, t):
    d = [t + 2*r - 2 - 2*k for k in range(r)]
    sq = [v*v for v in d]
    full = prod(d) * prod(sq[i]-sq[j] for j in range(r) for i in range(j))
    removed = [v*prod(abs(sq[i]-sq[j]) for j in range(r) if j != i)
               for i, v in enumerate(d)]
    return [[0 if i == j else
             (1 if i > j else -1) * (-1)**((i+j-1) % 2) *
             (full * abs(sq[i]-sq[j]) // (removed[i]*removed[j]))
             for j in range(r)] for i in range(r)]

def boundary_weights(r, t, norm):
    # Low bidegrees of (y-z)S: numerator cofactors, followed by division
    # by (1-y)^(2r-3) (1-z)^(2r-3) (1-yz).
    c = minor_data(r, t)
    s = 2*r-3
    b = [comb(k+s-1, s-1) for k in range(t+1)]
    prev = []
    w = [0]*(t+1)
    total = 0
    for p in range(t):
        u = p+1
        row = [sum(b[u-i]*c[i][j] for i in range(min(r, u+1)))
               for j in range(min(r, u))]
        row.extend([0]*(u-len(row)))
        for _ in range(s):
            row = list(accumulate(row))
        for q in range(1, u):
            row[q] += prev[q-1]
        prev = row
        for q, m in enumerate(row):
            assert m >= 0
            total += (u-q)*m
            w[p] -= (t-q+1)*m
            if q >= 1:
                w[q-1] += (t-p)*m
    w[t] = total
    assert total * prod(i+j-1 for j in range(1,r+1) for i in range(1,j+1)) == \
        norm * prod(t+i+j-2 for j in range(1,r+1) for i in range(1,j+1))
    return w

def brute(r, a, t):
    lam = [r+a-1, *range(r, 0, -1)]
    cells = [(i,j) for i,n in enumerate(lam)
             for j in range(i + (r-1 if i == 0 else 0), i+n)]
    val = {}
    def go(k):
        if k == len(cells):
            return 1
        i,j = cells[k]
        ans = 0
        for v in range(max(val.get((i-1,j),0), val.get((i,j-1),0)), t):
            val[i,j] = v
            ans += go(k+1)
        return ans
    return go(0)

def monomials(values):
    n = len(values)-1
    d = []
    while values:
        d.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    # Horner conversion from forward differences, with common denominator n!.
    v = [d[n]]
    scale = 1
    for k in range(n-1,-1,-1):
        scale *= k+1
        v = [scale*d[k]-k*v[0], *(v[i-1]-k*v[i] for i in range(1,len(v))), v[-1]]
    assert v[0] == 0 and sum(v) == scale
    return v, scale

def scan(r, amax):
    tri = r*(r+1)//2
    norm = minor_data(r,1)[1][0]
    values = {a:[0] for a in range(3,amax+1)}
    for t in range(1,tri+amax+2):
        w = boundary_weights(r,t,norm)
        for a, seq in values.items():
            if t > tri+a+1:
                continue
            num = sum(w[s]*comb(s+a-1,a) for s in range(1,t+1))
            count, rem = divmod(num,norm)
            assert rem == 0
            if r <= 4 and a in (3,5) and t <= 3:
                assert count == brute(r,a,t)
            seq.append(count)
    summary = []
    for a, seq in values.items():
        n = tri+a
        v, den = monomials(seq[:-1])
        assert sum(c*(n+1)**i for i,c in enumerate(v)) == den*seq[-1]
        bad = [(i,Fraction(c,den)) for i,c in enumerate(v) if c < 0]
        if bad:
            print("NEGATIVE",r,a,"lambda",(r+a-1,*range(r,0,-1)),
                  "mu",(r-1,), "coefficients",bad,flush=True)
            return True
        summary.append((Fraction(v[1],den),a))
        if (r,a)==(3,3):
            print("small certificate: counts",seq[:-1],"scaled coefficients",v,
                  "denominator",den,flush=True)
    lo, hi = min(summary), max(summary)
    print("r",r,"a=3..",amax,"all nonconstant coefficients positive" if
          all(x[0]>0 for x in summary) else "all coefficients nonnegative",
          "linear min",str(lo[0]),"at",lo[1],"max",str(hi[0]),"at",hi[1],flush=True)
    return False

for r in range(3,15):
    if scan(r,64):
        break
```
