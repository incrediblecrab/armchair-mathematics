```python
from functools import cache
from itertools import accumulate
from math import comb, factorial
import sympy as sp

@cache
def gb(q,n,k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(q,n-1,k-1) + q**k*gb(q,n-1,k)

@cache
def generic(q,k):
    proper = sorted(((j,b,c) for j in range(3) for b in range(3)
                     for c in range(min(k,3-j-b)+1)), key=sum)
    Y = proper + [(2,2,k)]
    dims = list(map(sum,proper)) + [4]
    ext = []
    for j,b,c in Y:
        ext.append([(v,gb(q,2-j,J-j)*gb(q,2-b,B-b)*comb(k-c,C-c))
                    for v,(J,B,C) in enumerate(Y)
                    if J>=j and B>=b and C>=c])
    outside = {(i,l,J): gb(q,5-i,l)*q**((2-J)*l)
               for i in range(6) for l in range(6-i) for J in range(3)}
    P = {}
    for i in reversed(range(6)):
        for y in reversed(range(len(Y))):
            d = 9-i-dims[y]
            if not d:
                P[i,y] = [1]
                continue
            diff = [0]*(d+2)
            for v,n in ext[y]:
                for l in range(6-i):
                    h = l+dims[v]-dims[y]
                    if not h:
                        continue
                    w = n*outside[i,l,Y[v][0]]*(1 if h%2 else -1)
                    for a,coeff in enumerate(P[i+l,v]):
                        val = w*coeff
                        diff[a] += val
                        diff[a+h+1] -= val
            poly = list(accumulate(diff[:d+1]))
            poly[d] += (-1)**d
            assert poly.pop() == 0 and poly == poly[::-1]
            P[i,y] = poly
    rem = P[0,0][:]
    g = []
    for a in range(5):
        c = rem[a]
        g.append(c)
        for t in range(9-2*a):
            rem[a+t] -= c*comb(8-2*a,t)
    assert not any(rem)
    return tuple(g)

# Coefficients in ordinary powers from values at 0,...,D.
# For an integer-coefficient input polynomial each division is exact.
def fit(vals):
    v = list(vals)
    basis = [1]
    result = [0]*len(v)
    for d in range(len(result)):
        a,r = divmod(v[0],factorial(d))
        assert not r
        for i,b in enumerate(basis):
            result[i] += a*b
        basis = [b-d*c for b,c in zip([0]+basis,basis+[0])]
        v = [b-a for a,b in zip(v,v[1:])]
    return result

# A flag projects to flags in A and B, of Gaussian degree <=21 and <=1.
# Its proper patch stages cumulatively select <=3 distinct generic labels;
# nested choices contribute (k)_c / product(factorial(step size)), c<=3.
# Thus 6G is integral in (q,k) with separate degrees <=(22,3).
z,w,t = sp.symbols("z w t")
P = []
for a in range(5):
    qcoeff = [fit([6*generic(2+i,k)[a] for i in range(23)]) for k in range(4)]
    terms = {(i,j):b for i,col in enumerate(zip(*qcoeff))
             for j,b in enumerate(fit(col)) if b}
    P.append(sp.Poly.from_dict(terms,(z,w),domain=sp.ZZ))
for q,k in [(4,4),(4,16),(4,64),(5,12),(17,0),(32,1),(37,37**3)]:
    assert [f.eval({z:q-2,w:k}) for f in P] == [6*c for c in generic(q,k)]
print("Reconstructed 6G(q=2+z,k=w), coefficient bidegrees:",
      [f.degree_list() for f in P], flush=True)

def discr(fs):
    e,d,c,b,a = fs
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return 4*I**3-J**2

def stats(f):
    cs = list(map(int,f.coeffs()))
    neg = sum(1 for c in cs if c<0)
    return (f.degree_list(),len(cs),neg,min(cs),int(f.TC()))

def translate(f,h,l):
    D = {}
    for (i,j),val in f.terms():
        for a in range(i+1):
            v = int(val)*comb(i,a)*h**(i-a)
            for b in range(j+1):
                key = (a,b)
                D[key] = D.get(key,0)+v*comb(j,b)*l**(j-b)
    return sp.Poly.from_dict(D,(z,w),domain=sp.ZZ)

disc = discr(P)
print("stats=(degrees, nonzero terms, negative terms, minimum nonzero coefficient, constant)")
for h,l in [(0,0),(2,4)]:
    print("orthant q>=",2+h,"k>=",l,flush=True)
    for label,f in [("constant",P[0]),("leading",P[4]),("27disc",disc)]:
        print(label,stats(translate(f,h,l) if h or l else f),flush=True)

T = sp.Poly(t,t,domain=sp.ZZ)
for p in (1,2,3):
    polys = []
    for f in P:
        S = 0*T
        for (i,j),c in f.terms():
            S += c*(T+2)**i*(T+4)**(p*j)
        polys.append(S)
    print("slice k=q^p, p=",p,"in q-4; (degree,terms,negative,min,constant)")
    for label,f in [("constant",polys[0]),("leading",polys[4]),("27disc",discr(polys))]:
        print(label,stats(f),flush=True)

def variations(s):
    v = [a for a in s if a]
    return sum(a!=b for a,b in zip(v,v[1:]))
for q,k in [(2,0),(4,4)]:
    G = sp.Poly.from_list(list(reversed(generic(q,k))),t,domain=sp.QQ)
    seq = G.sturm()
    print("anchor",q,k,"gamma",generic(q,k),"V(-inf),V(0)",
          variations([(-1)**s.degree()*sp.sign(s.LC()) for s in seq]),
          variations([sp.sign(s.eval(0)) for s in seq]),flush=True)
```
