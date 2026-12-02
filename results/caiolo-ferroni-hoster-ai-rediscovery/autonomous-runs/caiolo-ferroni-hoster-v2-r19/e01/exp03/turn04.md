```python
from functools import cache
from itertools import combinations_with_replacement
from sympy import ZZ, Poly, factor_list
from sympy.polys.rings import ring

R, q = ring("q", ZZ)
one, zero = R.one, R.zero

@cache
def G(n,k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return G(n-1,k-1) + q**k * G(n-1,k)

# Compute -4 Gamma(-(q-1)/2) directly in ZZ[q], without clearing a denominator.
def weight(T):
    powers = [-4*one, 2*(q-1), -(q-1)**2]
    return sum((powers[S.bit_count()] * (-1)**(5-S.bit_count()-T.bit_count())
                for S in range(16) if not (S & (S<<1)) and not (S&T)), zero)

def rows(D,m):
    out = {}
    for T in range(32):
        ranks = [i+1 for i in range(5) if T & (1<<i)]
        w = weight(T)
        for dims in combinations_with_replacement(range(1,D+1),len(ranks)):
            k = d = seen = 0
            v = w
            for r,e in zip(ranks,dims):
                h = r-e
                if h < k or (D == 3 and h > 3):
                    break
                v = v*G(h,k)*q**(d*(h-k))
                k,d = h,e
                seen |= 1<<e
            else:
                if D == 2:
                    n = m if seen & 2 else one
                else:
                    n = [one,q+m,q*m+2,2*q*m+q+m][(seen>>1)&3]
                out[d,k] = out.get((d,k),zero) + v*n
    return out

def value(rows,K):
    return sum((v*G(K,k)*q**(d*(K-k)) for (d,k),v in rows.items() if k<=K), zero)

# In n=N-6 the separator is of degree <=5 in q^n. Use the polynomials
# [n choose j]_q for 0<=j<=5 as the basis. Their evaluations are unit triangular.
for D in (2,3):
    for side,m in (("lower",2*one),("upper",q+int(D==2))):
        acc = rows(D,m)
        cs = []
        for n in range(6 if D==2 else 1):
            c = value(acc,6-D+n)-sum((v*G(n,j) for j,v in enumerate(cs)),zero)
            cs.append(c)
            const,fac = factor_list(c.as_expr())
            small = []
            remaining = 1
            for f,mul in fac:
                if Poly(f,q.as_expr()).degree()<=2:
                    small.append((str(f),mul))
                else:
                    remaining *= f**mul
            r = Poly(remaining, q.as_expr())
            shifted = r.shift(2)
            print("D,side,j:",D,side,n,"content:",const,"small factors:",small,
                  "residual degree:",r.degree(),"residual at 2:",r.eval(2),
                  "min residual coefficient after shift:",min(shifted.all_coeffs()))
            if r.degree()<=10:
                print("  residual:",r.as_expr())
        if D == 2:
            for n in (6,8):
                assert value(acc,4+n) == sum((v*G(n,j) for j,v in enumerate(cs)),zero)
```
