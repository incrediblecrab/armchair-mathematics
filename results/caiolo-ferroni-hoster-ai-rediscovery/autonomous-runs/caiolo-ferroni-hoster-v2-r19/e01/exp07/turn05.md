```python
from itertools import accumulate
from math import comb, factorial, gcd
from time import monotonic
import sympy as s

# Seek one reproducible separator-grid certificate for every full rank tested,
# including the ranks above 40. Try ordinary powers of m-2 first; these would
# certify the whole real half-line. Newton coefficients suffice for integers.
R = 64
y = s.Symbol("y")

def rows(M):
    W, T, out = [1], [[1]], [()]
    for r in range(1, R+1):
        c = 1+(r-1)*M
        W = [c*a+b for a,b in zip(W+[0], [0]+W)]
        diff = [0]*(r+1)
        for b in range(r-1):
            for i,v in enumerate(T[b]):
                w = W[b]*v
                diff[i+1] += w
                diff[i+r-b] -= w
        T.append(list(accumulate(diff))[:r])
        h = T[r].copy()
        for b in range(r):
            for i,v in enumerate(T[b]):
                h[i] += W[b]*v
        assert h == h[::-1] and h[0] == W[0]
        g = []
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(a*comb(r-1-2*j,i-j) for j,a in enumerate(g)))
        out.append(tuple(g))
    return out

def reduced(v):
    c = gcd(*v) or 1
    return tuple(a//c for a in v)

def bases(samples):
    n = len(samples)-2
    newton = []
    while len(samples)>1:
        newton.append(samples[0])
        samples = [tuple(b-a for a,b in zip(v,w)) for v,w in zip(samples,samples[1:])]
    assert not any(samples[0])
    # Expand n! * sum_j Newton_j (t)_j / j!, t=m-2, by nested multiplication.
    power = [newton[-1]]
    for j in range(n-1,-1,-1):
        scale = factorial(n)//factorial(j)
        power = ([tuple(scale*a-j*b for a,b in zip(newton[j],power[0]))] +
                 [tuple(a-j*b for a,b in zip(v,w)) for v,w in zip(power,power[1:])] +
                 [power[-1]])
    return list(map(reduced,power)), list(map(reduced,newton))

def ev(poly,p,b):
    # Evaluate at p/2^b, clearing the denominator by a positive factor.
    v,shift = poly[-1],0
    for a in poly[-2::-1]:
        shift += b
        v = v*p + (a << shift)
    return v

def grid_cert(polys,r):
    d = (r-1)//2
    if not all(p[0]>0 and p[-1]>0 for p in polys):
        return None
    for q in range(6):
        N = 1<<q
        bands, sign = [[]],1
        for e in range(-2*r,2*r+1):
            b = max(0,q-e)
            for j in range(N,2*N):
                p = -(j << max(0,e-q))
                v = ev(polys[-1],p,b)
                if v == 0:
                    continue
                sign1 = 1 if v>0 else -1
                if sign1 != sign:
                    bands.append([])
                    sign = sign1
                bands[-1].append((p,b))
        if sign != (-1)**d:
            bands.append([])
        if len(bands) != d+1:
            continue
        cert = []
        for i,band in enumerate(bands[1:-1],1):
            sign = (-1)**i
            for z in sorted(range(len(band)),key=lambda j: abs(2*j-len(band)+1)):
                p,b = band[z]
                if all(sign*ev(f,p,b)>0 for f in polys):
                    cert.append((p,b))
                    break
            else:
                break
        if len(cert)==d-1:
            return q,cert
    return None

def squarefree_sturm(g):
    P = s.Poly.from_list(list(g[::-1]),y,domain=s.ZZ).sqf_part()
    A = tuple(map(int,reversed(P.all_coeffs())))
    B = reduced(tuple(i*A[i] for i in range(1,len(A))))
    L,Z = [],[]
    while True:
        L.append((-1)**(len(A)-1)*A[-1])
        Z.append(A[0])
        if not B:
            break
        rem = list(A)
        while len(rem)>=len(B):
            a,b = rem[-1],B[-1]
            c = gcd(a,b)
            u,v = abs(b)//c,(a//c)*(1 if b>0 else -1)
            off = len(rem)-len(B)
            rem = [u*t for t in rem]
            for j,t in enumerate(B):
                rem[off+j] -= v*t
            while rem and rem[-1]==0:
                rem.pop()
            rem = list(reduced(rem)) if rem else []
        A,B = B,tuple(-v for v in rem)
    def variations(xs):
        a = [v>0 for v in xs if v]
        return sum(x!=z for x,z in zip(a,a[1:]))
    return P.degree(),variations(L),variations(Z)

start = monotonic()
table = [rows(M) for M in range(2,R+3)]
summary = []
for r in range(8,R+1):
    d = (r-1)//2
    power,newton = bases([row[r] for row in table[:r+1]])
    for g in (power[0],power[-1]):
        assert squarefree_sturm(g) == (d,d,0)
    for name,p in (("power",power),("Newton",newton)):
        cert = grid_cert(p,r)
        if cert is not None:
            break
    if cert is None:
        print("No common-grid certificate at rank",r,flush=True)
        break
    q,points = cert
    summary.append((r,name,q))
    if r in (8,24,40,48,64):
        print("r =",r,"basis =",name,"dyadic grid q =",q,
              "separators (numerator, denominator exponent) from 0 toward -infty =",
              points,flush=True)
    if monotonic()-start>210:
        break
print("Certified ranks by basis and grid refinement:",summary,flush=True)
```
