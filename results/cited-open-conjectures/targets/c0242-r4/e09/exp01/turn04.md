```python
from math import gcd, isqrt
from time import monotonic
from mpmath import iv
from sympy import Matrix
import sympy.polys.matrices.lll as lll

# Avoid converting a large exact rational to float in SymPy's nearest-integer step.
lll.mfloor = lambda x: x.numerator // x.denominator
iv.dps = 65

def gram_data(B):
    G = [[int(x) for x in row] for row in (B * B.T).tolist()]
    d = len(G)
    det = [1]
    H = []
    for k in range(d):
        p = G[k][k]
        assert p > 0
        H.append(G[k][k+1:].copy())
        for i in range(k+1, d):
            for j in range(i, d):
                G[i][j] = G[j][i] = (p*G[i][j] - G[k][i]*G[k][j]) // det[-1]
        det.append(p)
    return det, H

def sparse_reflection_test(m, r, upper, h=0, seconds=48):
    # For R_a(j)=a-j, each unlike unordered pair contributes to exactly one a.
    # A nonzero leading Fourier coefficient has zero imaginary part after
    # centering at a/2 for at most gcd(r,m) axes. Some other axis therefore
    # has at most W unlike pairs. Rotation reduces this axis to h=0 (odd m)
    # or to one of h=0,1 (even m).
    W = (m*m//4) // (m-gcd(r,m))
    reps = [j for j in range(m) if j < (h-j)%m]
    d, K = len(reps), 64
    scales = [iv.mpf(K)/iv.mpf(b) for b in upper]
    cols = []
    for j in reps:
        row = []
        for f, scale in zip((r,r-1),scales):
            v = scale*iv.sin(iv.pi*f*(2*j-h)/m)
            a = int(v.mid)
            if (v-a).a > iv.mpf("0.5"):
                a += 1
            elif (v-a).b < iv.mpf("-0.5"):
                a -= 1
            assert abs(v-a).b <= iv.mpf("0.501")
            row.append(a)
        cols.append(row)
    A = Matrix([[K*int(i==j) for j in range(d)] + cols[i] for i in range(d)])
    start = monotonic()
    B = A.lll(delta=0.90)
    det, H = gram_data(B)
    # Gram determinant equality certifies full index, not just row containment.
    assert det[-1] == K**(2*d-4) * (
        (K*K+sum(a*a for a,b in cols))*(K*K+sum(b*b for a,b in cols))
        - sum(a*b for a,b in cols)**2)
    rows = [[int(x) for x in row] for row in B.tolist()]
    for row in rows:
        assert all(x%K == 0 for x in row[:d])
        assert all(row[d+t] == sum(row[j]//K*cols[j][t] for j in range(d))
                   for t in (0,1))
    R2 = W*K*K + 2*(K+(501*W+999)//1000)**2
    x = [0]*d
    nodes = leaves = ternary = 0
    witnesses = []
    def visit(k, remaining):
        nonlocal nodes, leaves, ternary
        nodes += 1
        if nodes % 16384 == 0 and monotonic()-start > seconds:
            raise TimeoutError
        if k < 0:
            leaves += 1
            if not any(x):
                return
            v = [sum(t*row[j] for t,row in zip(x,rows))//K for j in range(d)]
            if max(map(abs,v)) <= 1 and sum(map(abs,v))<=W:
                ternary += 1
                if len(witnesses)<2:
                    witnesses.append(v)
            return
        t = sum(a*b for a,b in zip(H[k],x[k+1:]))
        p = det[k+1]
        lim = isqrt(remaining*det[k])
        for z in range(-((lim+t)//p), (lim-t)//p+1):
            x[k] = z
            visit(k-1, (remaining*det[k]-(p*z+t)**2)//p)
        x[k] = 0
    try:
        visit(d-1, R2*det[-1])
        status = "complete"
    except TimeoutError:
        status = "partial"
    print("m,axis,W,status,nodes,leaves,nonzero short ternaries,time:",
          m,h,W,status,nodes,leaves,ternary,round(monotonic()-start,2),flush=True)
    if witnesses:
        print("first ternary:", witnesses[0],flush=True)

# Rational upper bounds rounded outwards from turn 2. No symmetry of b is assumed.
for m,r,bounds in [(79,39,("3.54e-15","8.62e-10")),
                   (83,41,("1.46e-13","1.05e-8")),
                   (85,42,("7.71e-13","3.21e-8")),
                   (87,43,("3.65e-12","9.11e-8"))]:
    sparse_reflection_test(m,r,bounds)
```
