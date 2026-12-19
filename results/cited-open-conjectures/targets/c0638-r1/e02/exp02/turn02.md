```python
from math import comb, log1p
from time import monotonic
import sys
import sympy as sp

sys.set_int_max_str_digits(0)

# Check the parameter inequalities needed to extend the proof of Lemma 3.8
# by one unit in n, independently of the exact mass calculations below.
t = sp.symbols("t", nonnegative=True)
h = 15*(5+t)
k = h+1
n = h*(5+t)+1
J = n-k+1  # largest Charlier index required
for name, expr in [
    ("Charlier index slack h^2-15J", h*h-15*J),
    ("shape-bound slack hk-15n", h*k-15*n),
    ("convolution increment slack", 151*h*h-4784*h-3120),
    ("final gap numerator", (100*k-1)**2-10000*k*h),
]:
    p = sp.Poly(expr, t)
    assert p.eval(0) > 0 and all(c >= 0 for c in p.all_coeffs())
    print(name, "=", p.as_expr(), flush=True)
assert 4*65**3 < 5*64**3 and 64**3*4**64 < 15*5**64

def four_counts(n, k):
    js = range(k-2, k+2)
    rows = {j: ([0], [1]) for j in js}
    choose = [1]
    fac = 1
    for s in range(1, n+1):
        fac *= s
        choose = [1] + [a+b for a,b in zip(choose,choose[1:])] + [1]
        w = [a*a for a in choose]
        for j,(H,A) in rows.items():
            if s <= j:
                H.append(0)
                A.append(fac)
                continue
            if s == j+1:
                hs = s
            else:
                v = (6-4*s)*s*s*H[-1]
                for a in range(j+1,(s+1)//2):
                    b = s-a
                    v += (12*a*b-4*s)*w[a]*H[a]*H[b]
                if not s%2 and s//2 > j:
                    a = s//2
                    v += (6*a*a-2*s)*w[a]*H[a]**2
                hs,rem = divmod(v, s*((s-1)**2-j*j))
                assert rem == 0
            H.append(hs)
            v = s*s*A[-1] - sum(w[a]*H[a]*A[s-a] for a in range(j+1,s+1))
            As,rem = divmod(v,s)
            assert rem == 0 and 0 < As <= fac
            A.append(As)
    # Verify both interior radial Toda identities at the extracted degree.
    d = n-1
    b = [comb(d,a) for a in range(d+1)]
    for j in (k-1,k):
        L,M,R = (rows[i][1] for i in (j-1,j,j+1))
        assert sum(b[a]**2*L[a]*R[d-a] for a in range(d+1)) == sum(
            (b[a]-(b[a-1] if a else 0))**2*M[a]*M[n-a]
            for a in range((n+1)//2))
    return [rows[j][1][n] for j in js]

for m in (8,9,10):
    start = monotonic()
    n,k = 15*m*m+1,15*m+1
    A = four_counts(n,k)
    L,M,R = (b-a for a,b in zip(A,A[1:]))
    assert min(L,M,R) > 0
    G = M*M-L*R
    print("m,n,k =", (m,n,k), "sign =", (G>0)-(G<0),
          "floor(10^15 G/M^2) =", 10**15*G//(M*M),
          "G mod 1000000007 =", G%1000000007,
          "mC =", format(m*log1p(G/(L*R)), ".12f"),
          "seconds =", round(monotonic()-start,2), flush=True)
    if G <= 0:
        print("P_left, P_center, P_right, G =", (L,M,R,G), flush=True)
        break
```
