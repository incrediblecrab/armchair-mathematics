```python
from math import comb, factorial
from fractions import Fraction
import sympy as sp

D = 32
z = sp.Symbol("z")
best = None

def pencil(d):
    # B_j(x) = 2^d d! binom((x-1)/2 + d-j, d), in ascending powers.
    A, B = [0]*(d+1), [0]*(d+1)
    for j in range(d+1):
        p = [1]
        for h in range(1, d+1):
            c = 2*(h-j)-1
            p = [c*v+w for v, w in zip(p+[0], [0]+p)]
        a = comb(d,j)**2
        b = 2*comb(d-2,j-1) if 1 <= j < d else 0
        for e, v in enumerate(p):
            A[e] += a*v
            B[e] += b*v
    C = 2**d * factorial(d)
    assert sum(A) == C and sum(B) == 0
    assert sum(v*3**e for e,v in enumerate(A)) == C*(1+d*(d+1))
    assert sum(v*3**e for e,v in enumerate(B)) == 2*C
    for p in (A,B):
        assert not any(p[1-d%2::2])
        for e in range(d%2,d+1,2):
            p[e] *= 2**e * (-1)**((d-e)//2)
    return A,B,C  # A(y)-r B(y) = C F(y)

def jet(p, k):
    v = v1 = v2 = 0
    for c in reversed(p):
        v,v1,v2 = k*v+c, k*v1+v, k*v2+2*v1
    return v,v1,v2

for N in (15,16,23,24,31,32,47,48):
    d = N-1
    A,B,C = pencil(d)
    R = range(1,N//2+1)
    # Grid polynomials in k equal D^d times their originals at y=k/D.
    Ag,Bg = ([v*D**(d-e) for e,v in enumerate(p)] for p in (A,B))
    last,changes,witnesses = {},dict.fromkeys(R,0),set()
    for k in range(D*d+1):
        a,a1,a2 = jet(Ag,k)
        b,b1,b2 = jet(Bg,k)
        for r in R:
            f,f1,f2 = a-r*b,a1-r*b1,a2-r*b2
            # At 0 use the sign of F(y)/y for odd d.
            v = f1 if k == 0 and d%2 else f
            if v:
                sign = 1 if v > 0 else -1
                changes[r] += r in last and last[r] != sign
                last[r] = sign
            L = f1*f1-f*f2
            if L < 0:
                witnesses.add(r)
                y = Fraction(k,D)
                key = (N,y.denominator,r,y)
                if best is None or key < best[0]:
                    best = (key, Fraction(L, C*C*D**(2*d-2)))
    counts = {}
    for r in R:
        if changes[r] == d//2:
            counts[r] = d  # Disjoint sign-change intervals, parity, and degree.
        else:
            p = sp.Poly.from_list([A[e]-r*B[e] for e in range(d,-1,-2)],z)
            intervals = p.intervals(inf=0)
            counts[r] = d%2 + 2*sum(m for _,m in intervals)
    print("N",N,"grid positive sign changes",sorted(set(changes.values())),
          "real roots incl. multiplicity",sorted(set(counts.values())),
          "off-line cases (r,number off line)",[(r,d-n) for r,n in counts.items() if n<d],
          "r with negative Laguerre value",sorted(witnesses),flush=True)

if best:
    (N,_,r,y),value = best
    print("Exact witness (N,r,y,F'^2-F F''):",N,r,y,value)
else:
    print("No negative Laguerre value on the scanned grids.")
```
