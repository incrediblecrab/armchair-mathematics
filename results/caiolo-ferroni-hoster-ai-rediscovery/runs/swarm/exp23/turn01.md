```python
from functools import cache
from fractions import Fraction
from math import comb
import sympy as s

# t=x/(1+x)^2. Q_m(t)=(1+x+...+x^m)/(1+x)^m.
@cache
def Q(m):
    return tuple((-1)**i * comb(m-i, i) for i in range(m//2+1))

def add_product(out, weight, f, g):
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i+j] += weight*a*b

# Normalized dual augmented polynomial below one proper flat with
# a singleton coordinates and b whole lines, each line of length n.
@cache
def F(a, b, n):
    h = a+2*b
    if not h:
        return (1,)
    out = [0]*(h//2+1)
    for i in range(a+1):
        for q in range(b+1):
            for p in range(b-q+1):
                gap = h-i-p-2*q
                if gap:
                    w = comb(a,i)*comb(b,q)*comb(b-q,p)*n**p
                    add_product(out, (-1)**(gap+1)*w, F(i+p,q,n), Q(gap))
    return tuple(out)

@cache
def diagonal(k, n):
    r = k+2
    out = [0]*((r-1)//2+1)
    # Eliminate F_top between Props. 4.6 and 4.7: the top step
    # has normalized weight (-1)^(gap+1) Q_(gap-1).
    for b in range(k+1):
        for a in range(k-b+1):
            gap = r-a-2*b
            if gap > 0:
                w = comb(k,b)*comb(k-b,a)*n**a
                add_product(out, (-1)**(gap+1)*w, F(a,b,n), Q(gap-1))
    # Independent constant-term check using the truncated Mobius sum.
    mu = sum(comb(k,j)*(n-1)**j*comb(k-1,k+1-j)
             for j in range(2,k+1))
    assert out[0] == mu
    return tuple(out)

def basis(k):
    V = s.Matrix([[comb(k,j)*u**j for j in range(k+1)] for u in range(k+1)])
    B = V.inv()*s.Matrix([list(diagonal(k,4+u)) for u in range(k+1)])
    assert all(v.is_Integer for v in B)
    rows = [tuple(map(int,B.row(j))) for j in range(k+1)]
    u = k+1
    assert tuple(sum(comb(k,j)*u**j*rows[j][i] for j in range(k+1))
                 for i in range(B.cols)) == diagonal(k,4+u)
    return rows

def sign_at(f, z):
    p,q = z.numerator,z.denominator
    v, power = f[-1],1
    for a in reversed(f[:-1]):
        power *= q
        v = p*v+a*power
    return (v>0)-(v<0)

def separators(rows):
    d = len(rows[0])-1
    if not all(f[0]>0 and f[-1]>0 for f in rows):
        return None
    grid = sorted({Fraction(16+i,16)*Fraction(2)**e
                   for e in range(-4*d-12,4*d+12) for i in range(16)})
    runs = []
    for z in grid:
        signs = {sign_at(f,-z) for f in rows}
        if len(signs)==1 and 0 not in signs:
            sign = signs.pop()
            if runs and runs[-1][0]==sign:
                runs[-1][1].append(-z)
            else:
                runs.append((sign,[-z]))
    if [v for v,_ in runs] != [(-1)**i for i in range(d+1)]:
        return None
    return [min(points,key=lambda z:(abs(z.numerator)+z.denominator,abs(z)))
            for _,points in runs[1:-1]]

t,u = s.symbols('t u')
for k in range(4,13):
    B = basis(k)
    if k <= 5:
        print("k",k,"shifted elementary gamma rows (ascending powers):",B)
        pencil = sum((a+u*b)*t**i for i,(a,b) in enumerate(zip(B[0],B[1])))
        disc = s.Poly(s.discriminant(pencil,t),u)
        print("one growing line u=n1-4: discriminant, ascending coefficients:",
              list(reversed(disc.all_coeffs())))
        print("discriminant roots in [0,infinity):",disc.count_roots(0,s.oo))
    sep = separators(B)
    print("k",k,"common gamma separators from 0 toward -infinity:",
          None if sep is None else list(map(str,sep)),flush=True)
```
