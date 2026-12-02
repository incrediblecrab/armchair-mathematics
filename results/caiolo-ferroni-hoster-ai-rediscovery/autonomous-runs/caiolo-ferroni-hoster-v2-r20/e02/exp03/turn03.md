```python
from fractions import Fraction
from functools import cache
from math import comb, prod

separators = {
    9: ("-1/8", "-1/2", "-1"),
    13: ("-1/36", "-1/9", "-1/3", "-1", "-2"),
    17: ("-1/256", "-1/28", "-1/10", "-1/4", "-1/2", "-1", "-3"),
}

@cache
def S(n, j):
    if j < 0 or j > n:
        return 0
    if n == 0:
        return int(j == 0)
    return j*S(n-1, j) + S(n-1, j-1)

def endpoints(m):
    # H*(X,top) = A_b + u D_b. Solve (F*)^{-1} H* = (zeta^rev)^sgn
    # using the rank-gap kernel in Prop. 4.6, independently of Turn 2.
    A, D = [[1]], [[0]]
    out = {}
    for b in range(1, max(separators)+1):
        a, e = [0]*b + [(-1)**b], [0]*(b+1)
        for j in range(b):
            d = b-j
            all_upper = sum(comb(b,s)*S(b-s,j)*m**(d-s) for s in range(d+1))
            forbidden = S(b-1,j)*m**(d-1) if b >= 2 else 0
            survives = S(b-1,j-1)*m**d if b >= 2 else 0
            sign = (-1)**(d+1)
            for i,(v,w) in enumerate(zip(A[j],D[j])):
                c = sign*all_upper*v
                f = sign*(survives*w-forbidden*v)
                for ell in range(i,i+d+1):
                    a[ell] += c
                    e[ell] += f
        assert a.pop() == 0 and e.pop() == 0
        A.append(a)
        D.append(e)
        if b not in separators:
            continue
        for k in (0,b):
            h = [v+(b-k)*w for v,w in zip(a,e)]
            assert h == h[::-1]
            assert h[0] == prod(1+i*m for i in range(b-1))*(1+(b-1)*m-b+k)
            g = []
            for i in range((b+1)//2):
                g.append(h[i]-sum(c*comb(b-1-2*j,i-j) for j,c in enumerate(g)))
            out[b,k] = g
    return out

# Each transition b -> j has m-degree <= b-j. Induction therefore bounds
# every coefficient of A_b, D_b, and the endpoint gammas by degree b in m.
data = {m:endpoints(m) for m in [*range(2,20),32,256]}
assert data[2][9,0] == [16216200,1138717614,9074102496,12017921472,1439907840]
assert data[2][9,9] == [34459425,2401577382,18832172208,24491995776,2879815680]

def shifted_coeffs(values):
    # Exact coefficients in y=m-2, from Newton differences on 0,...,r.
    coeff = [0]*len(values)
    basis, fac = [1], 1
    for j in range(len(values)):
        a, rem = divmod(values[0],fac)
        assert not rem
        for i,w in enumerate(basis):
            coeff[i] += a*w
        values = [b-a for a,b in zip(values,values[1:])]
        basis = [v-j*w for v,w in zip([0]+basis,basis+[0])]
        fac *= j+1
    while len(coeff)>1 and coeff[-1] == 0:
        coeff.pop()
    return coeff

def signed_value(g, z, sign):
    if z is None:
        return g[-1]
    p,q = z.numerator,z.denominator
    return sign*sum(a*p**i*q**(len(g)-1-i) for i,a in enumerate(g))

for r,points in separators.items():
    tests = [(Fraction(0),1)] + [(Fraction(z),(-1)**i) for i,z in enumerate(points,1)]
    tests.append((None,1))  # positive leading coefficient
    counts = [0,0,0]
    degrees, minima = set(), []
    proved = 0
    for k in (0,r):
        for z,sgn in tests:
            def value(m):
                return signed_value(data[m][r,k],z,sgn)
            c = shifted_coeffs([value(m) for m in range(2,r+3)])
            assert all(sum(a*(m-2)**i for i,a in enumerate(c)) == value(m)
                       for m in (32,256))
            assert c[0] > 0
            degrees.add(len(c)-1)
            minima.append(min(c))
            for a in c:
                counts[1+(a>0)-(a<0)] += 1
            if min(c) >= 0:
                proved += 1
            else:
                import sympy as sp
                y = sp.Symbol("y")
                P = sp.Poly.from_list(c[::-1],y,domain=sp.ZZ)
                n = P.count_roots(0,sp.oo)
                if n == 0:
                    proved += 1
                print("Sturm fallback",r,k,str(z),"nonnegative roots",n)
    print("r",r,"proved sign polynomials for every m>=2:",proved,"of",2*len(tests),
          "; degrees",sorted(degrees),"; coefficients (negative,zero,positive)",counts,
          "; minimum coefficient",min(minima))
```
