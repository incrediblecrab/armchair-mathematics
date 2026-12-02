```python
from math import comb, factorial, prod
from collections import Counter

def disc(a, b, c, d):
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

# Theorem 4.9: coefficients of each flag f-number in the four gamma entries.
flags = []
for m in range(64):
    rs = [i+1 for i in range(6) if m & (1 << i)]
    w = [0]*4
    for s in range(32):
        c = 63 ^ s
        if not (s & (s << 1)) and (m & c) == m:
            w[s.bit_count()] += (-1)**(c.bit_count()-m.bit_count())
    flags.append((rs,w))

# Integer matrix for extracting monomial coefficients from values at 0,...,24.
fac = factorial(24)
cols = []
for j in range(25):
    a = [(-1)**(24-j)*comb(24,j)]
    for k in range(25):
        if k != j:
            a = [u-k*v for u,v in zip([0]+a,a+[0])]
    cols.append(a)
L = list(zip(*cols))

def coefficients(values):
    out = []
    for row in L:
        v, r = divmod(sum(a*b for a,b in zip(row,values)),fac)
        assert r == 0
        out.append(v)
    return out

def slice_at(q):
    p = [q**i for i in range(8)]
    D = prod(p[6]-p[i] for i in range(6))
    W = {}
    for rs,w in flags[1:]:
        den = prod(p[b]-p[i] for a,b in zip([0]+rs,rs) for i in range(a,b))
        scale, rem = divmod(D,den)
        assert rem == 0
        v = W.setdefault((rs[0],rs[-1]),[0]*4)
        for u in range(4):
            v[u] += scale*w[u]
    grid = []
    for t in range(25):
        # N=q^7(1+t), K=q^6(1+t)/(1+s). Admissible t,s are nonnegative.
        N, Knum = p[7]*(1+t), p[6]*(1+t)
        A = [1]
        for j in range(6):
            A.append(A[-1]*(N-p[j]))
        U = [D*w for w in flags[0][1]]
        B = [[0]*4 for _ in range(7)]
        for (i,j),v in W.items():
            tail = A[j]//A[i]
            for u in range(4):
                U[u] += v[u]*A[j]
                B[i][u] += v[u]*tail
        vals = []
        for s in range(25):
            C = 1+s
            g = [C**6*u for u in U]
            f = 1
            for i in range(1,7):
                f *= Knum-C*p[i-1]
                mult = f*C**(6-i)
                for u in range(4):
                    g[u] -= mult*B[i][u]
            if (q,s,t) == (2,0,0):
                assert g == [D*v for v in (615195,6600833,11353866,1747565)]
            vals.append(disc(*g))
        grid.append(coefficients(vals))
    return [v for col in zip(*grid) for v in coefficients(col)]  # 25*sdeg+tdeg

# D/den is polynomial: apart from q^(15-binomial(j,2)), it is a
# Gaussian multinomial for the flag gaps times prod_{d=j+1}^6(q^d-1).
# Degree(D/den)=36-sum b*(b-a). The cleared gamma entries therefore
# have degrees <= (57,6,6) in (q,s,t), giving (228,24,24) for disc.
samples = []
for q in range(2,231):
    row = slice_at(q)
    samples.append(row)
    if q in (2,8,64,230):
        print("q =",q,"negative s,t coefficients =",sum(x<0 for x in row),flush=True)

# Exact Newton expansion in binomial(q-2,d); no extrapolation by trend.
counts = Counter()
bad = []
highest = -1
for idx, col in enumerate(zip(*samples)):
    a = list(col)
    for d in range(229):
        v = a[0]
        counts[(v>0)-(v<0)] += 1
        if v:
            highest = max(highest,d)
        if v < 0 and len(bad)<15:
            bad.append((idx//25,idx%25,d))
        a = [y-x for x,y in zip(a,a[1:])]
print("basis s^i t^j binomial(q-2,d): positive,zero,negative =",
      counts[1],counts[0],counts[-1])
print("highest nonzero Newton order =",highest,
      "constant at (2,0,0) =",samples[0][0])
print("first negative indices (i,j,d) =",bad)
```
