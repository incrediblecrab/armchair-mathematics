```python
from functools import cache
from math import comb
import sympy as sp

x, v = sp.symbols("x v")

@cache
def gb(s, n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(s, n-1, k-1) + s**k * gb(s, n-1, k)

@cache
def weight(e, final):
    # Gamma coefficients of (-1)^(e+1) [e+1-final]_x.
    n = e - int(final)
    return tuple((-1)**(e+1+j)*comb(n-j, j) for j in range(n//2+1))

def step(degree, terms, final=False):
    a = [0]*(degree//2+1)
    for e, count, f in terms:
        for j, b in enumerate(weight(e, final)):
            for k, c in enumerate(f):
                a[j+k] += count*b*c
    return a

def mul(degree, a, b):
    out = [0]*(degree//2+1)
    for i, c in enumerate(a):
        for j, z in enumerate(b):
            out[i+j] += c*z
    return out

def graphs(s, d):
    D = d-1
    pg = [[1]]
    for j in range(1, d+1):
        pg.append(step(j, ((j-i, gb(s,j,i), pg[i]) for i in range(j))))

    # Aggregate inclusion-exclusion over all b != 0. Choosing j punctured
    # axes of a star, or j vertices of a simplex, gives the same B_j before
    # the extra choices of b_1 are counted.
    ie = [s**D] + [0]*D
    for j in range(1, D+1):
        B = (-1)**(j+1)*comb(D,j)*(s-1)**j*s**(D-j)
        ie[j-1] += s*B
        ie[j] -= B
    assert sum(ie) == s**d-s+1
    affine = []
    G = []
    for j in range(d+1):
        a = [(gb(s,d,j)+(s**d-1)*gb(s,D,j))*z for z in pg[j]]
        if j:
            h = j-1
            meet = sum(ie[i]*gb(s,D-i,h-i) for i in range(h+1))
            p = step(j, [(j-i, meet*gb(s,h,i), pg[i]) for i in range(j)]
                        + [(h-i, gb(s,D-i,h-i), affine[i]) for i in range(h)])
            affine.append(p)
            a = [u+w for u,w in zip(a,p)]
        den = s**(d-j)
        assert all(z % den == 0 for z in a)
        G.append([z//den for z in a])
    return G

def rows(s, d, G):
    # Above a graph over an i-space, counts of vertical superspaces use
    # the subspace lattice of dimension n=d-i. Thus [u^i]H*=G_i*C_(d-i).
    V = []
    C = []
    for n in range(d+1):
        terms = [(n+1, 1, [1])] + [(n-h, gb(s,n,h), V[h]) for h in range(n)]
        C.append(step(n, terms, True))
        V.append(step(n+1, terms))
    return [mul(d, G[i], C[d-i]) for i in range(d+1)]

def unGamma(a, d):
    return sp.Poly.from_list(
        [sum(z*comb(d-2*j,k-j) for j,z in enumerate(a) if j <= k <= d-j)
         for k in range(d,-1,-1)], x, domain=sp.ZZ)

def sturm(p):
    p = p.sqf_part()
    seq = [p, p.diff().primitive()[1]]
    while seq[-1].degree() > 0:
        q = seq[-1]
        r = -seq[-2].prem(q if q.LC() > 0 else -q)
        assert not r.is_zero
        seq.append(r.primitive()[1])
    def var(a):
        a = [z > 0 for z in a if z != 0]
        return sum(i != j for i,j in zip(a,a[1:]))
    return (p.degree(), var([(-1)**f.degree()*f.LC() for f in seq]),
            var([f.nth(0) for f in seq]), var([f.LC() for f in seq]))

seeds = (2,3,4,5,7,8,9,11,13,16,19,25,32)
for d in range(5,15):
    counts = {}
    for s in seeds:
        G = graphs(s,d)
        cert = sturm(unGamma(G[-1],d))
        counts[cert] = counts.get(cert,0)+1
        if cert[1]-cert[3] < cert[0]:
            R = rows(s,d,G)
            for m in range(1,101):
                u = s**(m-1)
                a = [sum(u**i*r[j] for i,r in enumerate(R)) for j in range(d//2+1)]
                p = unGamma(a,d)
                c = sturm(p)
                if c[1]-c[3] < c[0]:
                    print("FINITE HIT",s,d,m,p.all_coeffs()[::-1],c,flush=True)
                    break
    print("LIMIT SCREEN",d,counts,flush=True)

# For d=5,6,7 try to exclude all prime powers s and all m at once.
# With v=q/s-1, each [v^k] gamma has s-degree <= B=binom(d+1,2):
# G_i has at most [d choose i]_s*s^i times the full flag count in dimension i,
# and C_(d-i) has degree at most binom(d-i,2). Their degree bounds add
# to binom(d,2)+i. Exact division by s^(d-i) in G_i is polynomial:
# the remainder has smaller degree and is divisible by s^(d-i) at every prime s.
def family(s,d):
    R = rows(s,d,graphs(s,d))
    c = [sp.Poly.from_list(
        [sum(comb(i,k)*R[i][j] for i in range(k,d+1)) for k in range(d,-1,-1)],
        v, domain=sp.ZZ) for j in range(d//2+1)]
    if len(c) == 3:
        A,B,C = c
        disc = B**2-4*A*C
    else:
        A,B,C,D = c
        disc = B**2*C**2-4*A*C**3-4*B**3*D-27*A**2*D**2+18*A*B*C*D
    return [tuple(map(int,reversed(p.all_coeffs()))) for p in c+[disc]]

def newton_cert(samples, degree, start):
    block = samples[start-2:start-2+degree+2]
    width = max(map(len,block))
    a = [list(row)+[0]*(width-len(row)) for row in block]
    neg = pos = actual_degree = 0
    minimum = None
    constant = a[0][0]
    for j in range(degree+1):
        first = a[0]
        if any(first):
            actual_degree = j
        neg += sum(z < 0 for z in first)
        pos += sum(z > 0 for z in first)
        if any(z > 0 for z in first):
            m = min(z for z in first if z > 0)
            minimum = m if minimum is None else min(minimum,m)
        a = [[y-x for x,y in zip(lo,hi)] for lo,hi in zip(a,a[1:])]
    assert not any(a[0])
    low_pass = all(r[0] > 0 and min(r) >= 0 for r in samples[:start-2])
    return neg == 0 and constant > 0 and low_pass, (start,actual_degree,width-1,neg,pos,minimum,constant)

for d in (5,6,7):
    B = comb(d+1,2)
    disc_bound = (2*(d//2)-2)*B
    data = [family(s,d) for s in range(2,disc_bound+10)]
    for j,samples in enumerate(zip(*data)):
        bound = disc_bound if j == d//2+1 else B
        for start in (2,3,4,6,8):
            passed, cert = newton_cert(samples,bound,start)
            if passed:
                break
        print("ALL-FIELD",d,("disc" if j == d//2+1 else f"gamma{j}"),
              passed,"(start,s-degree,v-degree,#negative,#positive,min-positive,base-constant)",
              cert,flush=True)
```
