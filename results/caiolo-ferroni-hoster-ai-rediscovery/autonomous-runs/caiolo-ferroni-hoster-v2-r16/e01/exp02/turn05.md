```python
from math import comb
import sympy as sp

x, t, m, s = sp.symbols("x t m s")

def from_zeta(r, order):
    # Z[i,j] counts corank-j flats of Q_i. A new coordinate is either
    # a singleton, zero, or assigned to one of j blocks with an order-label.
    Z = [[1]]
    for i in range(1, r+1):
        a = Z[-1]
        Z.append([(1+j*order)*v + u for j,(v,u) in
                  enumerate(zip(a+[0],[0]+a))])
    # Summation by corank respects convolution because every upper interval
    # above a corank-j flat is Q_j. Implement Definitions 2.8, 3.1, 2.4.
    M, H = [[1]], [[1]]
    for i in range(1,r+1):
        M.append([-sum(Z[i][k]*M[k][j] for k in range(j,i))
                  for j in range(i)] + [1])
        h = [0]*i
        for j in range(i):
            d = i-j
            ker = [(-1)**d*M[i][i-p]*Z[i-p][j] for p in range(d+1)]
            assert sum(ker) == 0
            c = 0
            for p in range(d):
                c -= ker[p]  # coefficient p of ker/(x-1)
                for k,v in enumerate(H[j]):
                    h[p+k] += c*v
        assert h == h[::-1]
        H.append(h)
    h = H[-1][:]
    g = []
    for k in range((r-1)//2+1):
        g.append(h[k])
        for i in range(r-2*k):
            h[i+k] -= g[-1]*comb(r-1-2*k,i)
    assert not any(h)
    return sum(Z[-1]), H[-1], g

def sturm(data):
    p = sp.Poly.from_list(data[::-1],x,domain=sp.QQ)
    f = p.sqf_part()
    st = f.sturm()
    def var(seq):
        a = [1 if u>0 else -1 for u in seq if u]
        return sum(i!=j for i,j in zip(a,a[1:]))
    v = var([q.LC()*(-1)**q.degree() for q in st])
    w = var([q.eval(0) for q in st])
    return f.degree(), v, w, f.degree()-v+w

for r,b in [(6,3),(8,1),(9,3),(12,5)]:
    N,h,g = from_zeta(r,b)
    print("(r,m)",(r,b),"flats",N,"gamma",g,
          "H and gamma (square-free degree, V(-inf), V(0), deficit):",
          sturm(h),sturm(g),flush=True)

# Give a short certificate valid in the whole rank-six parameter family.
vals = [from_zeta(6,b)[2] for b in range(1,8)]
A,B,C = [sp.interpolate(list(zip(range(1,7),v)),m).expand()
         for v in zip(*vals[:6])]
assert [v.subs(m,7) for v in (A,B,C)] == vals[-1]
for name,v in [("Gamma(0)",A),("16 Gamma(-1/4)",16*A-4*B+C),
               ("leading coefficient",C)]:
    print(name, "factored in m:",sp.factor(v),flush=True)
print("rank 6 full gamma, coefficients ascending in t and factored in m:",
      [sp.factor(v) for v in (A,B,C)])
```
