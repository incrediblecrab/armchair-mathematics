```python
from collections import Counter
from fractions import Fraction
from math import isqrt
from time import monotonic
import sympy as S

x = S.symbols("z")
P = lambda expr: S.Poly(expr, x, domain=S.ZZ)
X = P(x)
F = (X+21)*(X+7)*(X+3)
b2, b4, b6, b8 = 124, 462, 1764, 1323

# d_n is psi_n for odd n, and psi_n/(2Y) for even n.
d = {1:P(1), 2:P(1)}
d[3] = 3*X**4+b2*X**3+3*b4*X**2+3*b6*X+b8
d[4] = (2*X**6+b2*X**5+5*b4*X**4+10*b6*X**3+10*b8*X**2
        +(b2*b8-b4*b6)*X+b4*b8-b6**2)
d[5] = 16*F**2*d[4]-d[3]**3
d[6] = d[3]*(d[5]-d[4]**2)
d[7] = d[5]*d[3]**3-16*F**2*d[4]**3
d[8] = d[4]*(d[6]*d[3]**2-d[5]**2)

def add(U,V):
    if U is None: return V
    if V is None: return U
    u,v = U
    w,t = V
    if u == w and v == -t: return None
    slope = (3*u*u+62*u+231)/(2*v) if U == V else (t-v)/(w-u)
    r = slope*slope-31-u-w
    return r, slope*(u-r)-v

def square(n):
    return n >= 0 and isqrt(n)**2 == n

I = (0,1,3,7)
pairs = [(c,s) for c in range(1,9) for s in range(8,70)
         if 57 <= s+7*c <= 69]
benchmark = [i for i in range(70) if square(1+24*i)]
print("pairs per k:", len(pairs), "benchmark:", benchmark, flush=True)
started = monotonic()

def run():
    for k in (3,5,7):
        B = d[k]**2
        A = X*B-4*F*d[k-1]*d[k+1]
        assert A.degree() == k*k and A.LC() == 1 and A.gcd(B).degree() == 0
        for u in (0,21,2520):
            v = isqrt(int(F.eval(u)))
            assert v*v == F.eval(u)
            U = (Fraction(u),Fraction(v))
            V = None
            for _ in range(k):
                V = add(V,U)
            if V is None:
                assert B.eval(u) == 0
            else:
                assert Fraction(int(A.eval(u)),int(B.eval(u))) == V[0]

        shapes, roots = Counter(), Counter()
        positive = seeds = windows = 0
        best = None
        for j,(c,s) in enumerate(pairs):
            if monotonic()-started > 230:
                print("TIME GUARD: first unprocessed (k,j,c,s):", (k,j,c,s),
                      "partial shapes:", dict(shapes), "roots:", dict(roots), flush=True)
                return
            M = 21+s*X
            H = A*M-21*c*X*B
            # Since gcd(A,B)=1, a common pole is possible only at -21/s.
            if B.eval(-S.Rational(21,s)) == 0:
                H = H.exquo(H.gcd(B*M))
            H = H.primitive()[1]
            _, factors = H.factor_list()
            shapes[tuple(sorted(g.degree() for g,e in factors for _ in range(e)))] += 1
            for g,e in factors:
                if g.degree() != 1: continue
                z = -S.Rational(g.TC(),g.LC())
                assert H.eval(z) == 0 and B.eval(z)*(21+s*z) != 0
                roots[str(z)] += 1
                if z <= 0: continue
                positive += 1
                t = z/21
                h,b = int(t.p),int(t.q)
                a,q = b*b,h*b
                indices = I + tuple(s+c*i for i in I)
                flags = tuple(square(a+q*i) for i in indices)
                print("positive (k,c,s,z,a,q), indices, square flags:",
                      (k,c,s,str(z),a,q), indices, flags, flush=True)
                if not all(flags): continue
                seeds += 1
                for start in range(max(indices)-69,1):
                    hits = tuple(i for i in range(70) if square(a+q*(start+i)))
                    windows += 1
                    row = (len(hits),a+q*start,q,hits)
                    if best is None or row[0] > best[0]: best = row
                    if len(hits) > len(benchmark):
                        print("WIN (count,initial,difference,relative indices):", row, flush=True)
        print("DONE k =", k, "factor-degree patterns:", dict(shapes),
              "rational roots by occurrence:", dict(roots), "positive:", positive,
              "eight-hit occurrences:", seeds, "windows:", windows, "best:", best,
              "elapsed:", round(monotonic()-started,1), flush=True)

run()
```
