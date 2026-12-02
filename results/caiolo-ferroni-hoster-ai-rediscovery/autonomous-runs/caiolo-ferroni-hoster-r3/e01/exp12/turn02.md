```python
from math import comb
from time import monotonic
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
from sympy.polys.euclidtools import dup_discriminant

# Decide whole parameter intervals for the same PG family.
U, u = ring("u", ZZ)
P, row = [[U.one]], [U.one]
start = monotonic()

def ev(p, t):
    v = 0
    for a in reversed(p):
        v = v*t + a
    return v

def disc_at(A, t):
    # Reciprocal in z is monic; reversal preserves the discriminant.
    return int(dup_discriminant([ZZ(ev(p,t)) for p in A], ZZ))

def discriminant(A):
    d = len(A)-1
    # Discriminant monomials have total degree 2d-2 and index weight d(d-1).
    best = {0:0}
    for _ in range(2*d-2):
        nxt = {}
        for s,b in best.items():
            for k,p in enumerate(A):
                nxt[s+k] = max(nxt.get(s+k,-1), b+len(p)-1)
        best = nxt
    D = best[d*(d-1)]
    vals = [disc_at(A,t) for t in range(D+1)]
    # Exact interpolation in the falling-factorial basis, then in monomials.
    c, fac = [], 1
    while vals and any(vals):
        v, rem = divmod(vals[0],fac)
        assert not rem
        c.append(v)
        vals = [y-x for x,y in zip(vals,vals[1:])]
        fac *= len(c)
    assert c
    h = [c[-1]]
    for i in reversed(range(len(c)-1)):
        h = [c[i]-i*h[0]] + [x-i*y for x,y in zip(h,h[1:])] + [h[-1]]
    assert ev(h,-2) == disc_at(A,-2)
    return h

def var(a):
    s = [x>0 for x in a if x]
    return sum(x!=y for x,y in zip(s,s[1:]))

def interval_var(h):
    # Positive t maps to u=1/(2(1+t)). Clear the positive denominator.
    # Taylor shift by 1 in sum_i h_i (2t)^(D-i).
    p = [h[0] << (len(h)-1)]
    for i in range(1,len(h)):
        a = h[i] << (len(h)-1-i)
        p = [a+p[0]] + [x+y for x,y in zip(p,p[1:])] + [p[-1]]
    return var(p), p[0]  # p[0]=2^D*Disc(1/2)

for n in range(1,21):
    row = [U.one] + [row[j-1]+u**j*row[j] for j in range(1,n)] + [U.one]
    delta = [U.zero]*(n+1)
    for j in range(n-1):
        for i,b in enumerate(P[j]):
            w = row[j]*b
            delta[i+1] = delta[i+1]+w
            delta[i+n-j] = delta[i+n-j]-w
    h, acc = [], U.zero
    for i in range(n):
        acc = acc+delta[i]
        h.append(acc + (U.one if i==0 else U.zero))
    assert h == h[::-1]
    P.append(h)
    d = (n-1)//2
    g, A = [], []
    for k in range(d+1):
        v = h[k]-sum((b*comb(n-1-2*i,k-i) for i,b in enumerate(g)), U.zero)
        g.append(v)
        p = v.exquo(u**k)
        a = [int(p.get((i,),0)) for i in range(p.degree()+1)]
        assert min(a)>=0 and a[0]==comb(n-1-k,k)
        A.append(a)
    assert A[0]==[1]
    if d<2:
        print("r =",n,"degree",d,"strictly positive coefficients for u>=0",flush=True)
        continue
    D = discriminant(A)
    assert D[0]>0
    V = var(D)
    if V==0:
        I, endpositive = 0, True
    else:
        I, end = interval_var(D)
        endpositive = end>0
    print("r, gamma degree, discriminant degree, Disc(0), variations on (0,infty),"
          " variations on (0,1/2), Disc(1/2)>0:",
          n,d,len(D)-1,D[0],V,I,endpositive,flush=True)
    if I or not endpositive:
        print("Needs further interval isolation at rank",n,flush=True)
        break
    if monotonic()-start > 175:
        break
```
