```python
from math import comb, prod

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    return c

# Write Z_x(s,t)=(-x)^d and Z_1(s,t)=(-1)^d. From the definitions,
# K=Z_x^{-1} Z_1, H*=A^{-1} Z_x, A=(Z_1-x Z_x)/(1-x).
# Expanding this inverse gives the following weight for an exact-rank flag.
def kernel_gamma_weight(R):
    bounds = (0,) + R + (7,)
    gaps = [b-a for a,b in zip(bounds, bounds[1:])]
    h = [(-1)**(7+len(gaps))]
    for d in gaps[:-1]:
        h = mul(h, [1]*(d+1))
    h = mul(h, [1]*gaps[-1])
    g = []
    for k in range(4):
        g.append(h[k] - sum(g[j]*comb(6-2*j,k-j) for j in range(k)))
    assert h == [sum(g[j]*comb(6-2*j,k-j) for j in range(4)
                     if 0 <= k-j <= 6-2*j) for k in range(7)]
    return g

# Basis of flag counts: e_0,...,e_6 in the seven class sizes, followed by b.
# For now all seven sizes are >=2, so every nonempty union spans v.
def flag_vector(R):
    f = [0]*8
    for p in range(len(R)+1):
        trans, unions = R[:p], R[p:]
        k = trans[-1] if trans else 0
        count = prod(comb(j,i) for i,j in zip(trans,trans[1:]))
        prev = k
        for r in unions:
            h = r-1
            if h == 0 or h < prev:
                count = 0
                break
            count *= comb(7-prev,h-prev)
            prev = h
        f[k] += count
    if R and R[-1] == 6:
        lower = R[:-1]
        k = lower[-1] if lower else 0
        f[7] = (comb(7,k)-7*comb(6,k))*prod(
            comb(j,i) for i,j in zip(lower,lower[1:]))
    return f

C = [[0]*8 for _ in range(4)]
flags = []
for mask in range(64):
    R = tuple(i+1 for i in range(6) if mask >> i & 1)
    f = flag_vector(R)
    flags.append(f)
    for i,w in enumerate(kernel_gamma_weight(R)):
        for j,a in enumerate(f):
            C[i][j] += w*a

# Independent weight check via the flag h-vector in Theorem 4.9.
for j in range(8):
    h = [f[j] for f in flags]
    for k in range(6):
        for mask in range(64):
            if mask & (1<<k):
                h[mask] -= h[mask^(1<<k)]
    g = [0]*4
    for S in range(32):
        if not (S & (S<<1)):
            g[S.bit_count()] += h[63^S]
    assert g == [row[j] for row in C]

print("gamma rows, columns e0..e6,b:", C)
slope = [row[-1] for row in C]

def gamma0(sizes):
    e = [1]
    for m in sizes:
        e = mul(e, [1,m])
    return [sum(a*b for a,b in zip(row[:7],e)) for row in C]

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def balanced(m,s):
    if s < 0:
        return 0
    return sum((-1)**j*comb(7,j)*comb(s-j*m+6,6)
               for j in range(min(7,s//m)+1))

samples = {2,3,4,8,32,128,256}
bad = []
minimum = None
n = 0
for m in range(2,257):
    base = gamma0([m]*7)
    for s in range(-1,7*(m-1)//2+1):  # remaining offsets by reflection
        b = balanced(m,s)
        g = [a+b*t for a,t in zip(base,slope)]
        D = disc(g)
        n += 1
        if minimum is None or D < minimum[0]:
            minimum = (D,m,s,b,g)
        if (D <= 0 or min(g) <= 0) and len(bad)<5:
            bad.append((m,s,b,g,D))
        if m in samples and s == 7*(m-1)//2:
            print("central m,s,b,g,Delta:", m,s,b,g,D)
print("equal-size exact tests, smallest Delta, exceptions:", n,minimum,bad)

minimum = None
bad = []
for m in range(2,65):
    for n in range(2,65):
        g = gamma0([m]*3+[n]*4)
        D = disc(g)
        if minimum is None or D < minimum[0]:
            minimum = (D,m,n,g)
        if (D <= 0 or min(g) <= 0) and len(bad)<5:
            bad.append((m,n,g,D))
print("mixed baseline tests, smallest Delta, exceptions:", 63**2,minimum,bad)
```
