```python
from collections import Counter
from functools import cache
from math import comb, factorial, prod
import sympy as s

def ranks(mask):
    return [k for k in range(1,7) if mask & (1 << (k-1))]

def flag_gamma(alpha):
    beta = list(alpha)
    for i in range(6):
        for m in range(64):
            if m & (1 << i):
                beta[m] -= beta[m ^ (1 << i)]
    return tuple(sum(beta[63 ^ m] for m in range(32)
                     if not (m & (m << 1)) and m.bit_count() == k) for k in range(4))

def differences(values):
    rows = []
    while values:
        rows.append(values[0])
        values = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(values, values[1:])]
    return rows

def polar_rows(q):
    e = 1 if q % 4 == 1 else -1
    def lines(k):
        return (q**k-1)//(q-1)

    @cache
    def hyper(T):
        a,d,D = T
        H = Counter()
        if a:
            H[a-1,d,D] = q**d*lines(a)
        if d:
            base = q**(d-1)
            eps = D*e**(d//2)
            adjust = 0 if d%2 else eps*q**((d-2)//2)
            iso = lines(d-1)+adjust
            if iso:
                H[a+1,d-2,D*e] = iso
            for u in (-1,1):
                N = base + eps*u*q**(d//2) if d%2 else base-adjust
                if N:
                    assert N%2 == 0
                    H[a,d-1,D*u] = N//2
        assert sum(H.values()) == lines(a+d)
        return H

    @cache
    def sections(T):
        dim = sum(T[:2])
        layer = {T:1}
        out = []
        for codim in range(dim+1):
            for U,c in layer.items():
                a,d,D = U
                if d==0 or d>=3 or (d==2 and D*e==1):
                    out.append((dim-codim,U,c))
            if codim < dim:
                layer2 = Counter()
                for U,c in layer.items():
                    for W,m in hyper(U).items():
                        layer2[W] += c*m
                den = lines(codim+1)
                assert all(x%den==0 for x in layer2.values())
                layer = {W:x//den for W,x in layer2.items()}
        return out

    @cache
    def flag(T,j,mask):
        if not mask:
            return 1
        k = mask.bit_length()
        rem = mask ^ (1 << (k-1))
        return sum(m*comb(j,k-r)*flag(W,k-r,rem) for r,W,m in sections(T) if 0<=k-r<=j)

    def g(n):
        return flag_gamma([flag((0,7,1),n,m) for m in range(64)])
    B = differences([g(n) for n in range(7)])
    assert g(14) == tuple(sum(comb(14,j)*row[i] for j,row in enumerate(B)) for i in range(4))
    return B

def subset_flags(h,mask):
    c = 1
    for k in reversed(ranks(mask)):
        c *= comb(h,k)
        h = k
    return c

def correction(h):
    return flag_gamma([
        subset_flags(h,m^32) - comb(h,6)*subset_flags(6,m^32) if m & 32 else 0
        for m in range(64)
    ])

C = differences([correction(h) for h in range(7,14)])
assert C[0] == (-1,-114,-720,-272)
assert all(correction(h)[0] == -comb(h-1,6) for h in range(7,20))
assert polar_rows(3)[0] == (1305750537,7442859879,7328891934,678000960)

u,v = s.symbols('u v')
def poly(expr):
    return s.Poly(expr,u,v,domain=s.ZZ)

def basis(arg):
    return [(720//factorial(j))*prod((arg-i for i in range(j)),start=poly(1)) for j in range(7)]

# u=h-7, v=n-h; coefficients of the computed gammas are scaled by 720.
BN, BC = basis(poly(7+u+v)), basis(poly(u))
for q in (25,49,125):
    B = polar_rows(q)
    print("q, flag-derived G_P(0), highest Newton row:",q,B[0],B[-1],flush=True)
    g = [sum(B[j][i]*BN[j]+C[j][i]*BC[j] for j in range(7)) for i in range(4)]
    d,c,b,a = g
    D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    for name,p in zip(('g0','g1','g2','g3','Delta'),[*g,D]):
        terms = p.terms()
        neg = [mon for mon,val in terms if val<0]
        print(name, "degrees(u,v,total)", (p.degree(u),p.degree(v),p.total_degree()),
              "nonzero,negative:",len(terms),len(neg),"negative examples:",neg[:8])
    if all(val>0 for _,val in D.terms()):
        mon,smallest = min(D.terms(),key=lambda z:z[1])
        print("minimum nonzero unscaled Delta coefficient, exponents:",
              s.Rational(smallest,720**4),mon)
    print("Delta(q,h=7,n=7) =",s.Rational(D.coeff_monomial(1),720**4),flush=True)
```
