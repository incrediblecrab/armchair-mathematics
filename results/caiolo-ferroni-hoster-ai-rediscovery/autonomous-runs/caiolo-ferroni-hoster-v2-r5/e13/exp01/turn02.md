```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb, factorial, lcm
import sympy as sp

qvar, t = sp.symbols("q t")
def poly(x):
    return sp.Poly(x, qvar, domain=sp.QQ)

one, zero, qpol = poly(1), poly(0), poly(qvar)
br = [sum((qpol**j for j in range(d)), zero) for d in range(8)]

# (d,k,s): ambient dimension, dimension after quotienting the totally
# singular radical, and Witt sign (+/- for even k, 0 for odd k).
@cache
def hyper(T):
    d,k,s = T
    h = defaultdict(lambda: zero)
    if d > k:
        h[d-1,k,s] += qpol**k * br[d-k]
    if k % 2:
        l = k//2
        if l:
            h[d-1,k-2,0] += br[k-1]
        for a in (1,-1):
            count = (qpol**l * (qpol**l+a)).mul_ground(sp.Rational(1,2))
            if not count.is_zero:
                h[d-1,k-1,a] += count
    elif k:
        tangent = br[k-1] + s*qpol**(k//2-1)
        if not tangent.is_zero:
            h[d-1,k-2,s] += tangent
        h[d-1,k-1,0] += br[k]-tangent
    assert sum(h.values(),zero) == br[d]
    return dict(h)

@cache
def gaussian(d,j):
    if j in (0,d):
        return one
    return gaussian(d-1,j-1) + qpol**j * gaussian(d-1,j)

@cache
def subtypes(T):
    d = T[0]
    out = {T:one}
    tot = defaultdict(lambda:zero)
    for U,n in hyper(T).items():
        for V,b in subtypes(U).items():
            tot[V] += n*b
    for V,v in tot.items():
        j = V[0]
        # Count hyperplanes through a fixed j-subspace, without imposing
        # any spanning condition at the intermediate hyperplane.
        out[V] = v.exquo(br[d-j])
        assert out[V].degree() <= j*(d-j)
    for j in range(d+1):
        assert sum((b for V,b in out.items() if V[0]==j),zero) == gaussian(d,j)
    return out

core1, infinity = (7,7,0), (6,6,1)
subtypes(core1)
subtypes(infinity)

def ev(c,x):
    v = 0
    for z in reversed(c):
        v = x*v+z
    return v

@cache
def packed(T):
    row = []
    for U,p in subtypes(T).items():
        den,a = p.clear_denoms(convert=True)
        row.append((U, int(den), tuple(int(v) for v in reversed(a.all_coeffs()))))
    return row

def both(q, m):
    @cache
    def sub(T):
        out = {}
        for U,den,c in packed(T):
            z = ev(c,q)
            out[U] = z//den if z%den == 0 else Fraction(z,den)
        return out

    def spans(mode,T):
        d,k,s = T
        if not d:
            return True
        if mode == "N":
            # Over F2 the hyperbolic plane has just one nonsingular point.
            return k>0 and not (q==2 and k==2 and s==1)
        return k==0 or k>=3 or (k==2 and s==1)

    @cache
    def lower(mode,T):
        d = T[0]
        c = {}
        for U,n in sub(T).items():
            if mode=="A":
                # Affine flats with direction U are the q^(d-dim U) cosets.
                c["A",U] = n*q**(d-U[0])
                if spans("I",U):
                    c["I",U] = n
            elif spans(mode,U):
                c[mode,U] = n
        return c

    def rk(mode,T):
        return T[0]+(mode=="A")

    assert sum(n for (mode,U),n in lower("N",core1).items() if rk(mode,U)==1) == q**6
    assert sum(n for (mode,U),n in lower("A",infinity).items() if rk(mode,U)==1) == (
        q**6+sum(q**j for j in range(5))+q*q)

    @cache
    def F(mode,T,l):
        r = rk(mode,T)+l
        if not r:
            return (1,), (1,)
        by = [[0]*(r-gap+1) for gap in range(r+1)]
        for (u,U),n in lower(mode,T).items():
            for b in range(l+1):
                gap = r-rk(u,U)-b
                if not gap:
                    continue
                mult = n*m if (l,b)==(2,1) else n
                f,_ = F(u,U,b)
                for j,v in enumerate(f):
                    by[gap][j] += mult*v
        f = [0]*(r+1)
        h = [0]*r
        for gap in range(1,r+1):
            sg = 1 if gap%2 else -1
            for j,v in enumerate(by[gap]):
                for a in range(j,j+gap):
                    h[a] += sg*v
                f[j+gap] += sg*v
        # H = F Z; F = B^{-1}. The highest power of each signed
        # geometric sum cancels in H but is retained in F.
        for j,v in enumerate(h):
            f[j] += v
        assert h==h[::-1]
        return tuple(f),tuple(h)

    results = []
    for mode,T in (("N",core1),("A",infinity)):
        _,h = F(mode,T,2)
        g = []
        for a in range(5):
            g.append(h[a]-sum(g[b]*comb(8-2*b,a-b) for b in range(a)))
        assert all(h[a]==sum(g[b]*comb(8-2*b,a-b) for b in range(5)
                             if b<=a<=8-b) for a in range(9))
        results.append(g)
    return results

def interpolate(vals):
    out = [Fraction(0)]*len(vals)
    basis = [1]
    for k in range(len(vals)):
        v = Fraction(vals[0],factorial(k))
        for j,x in enumerate(basis):
            out[j] += v*x
        basis = [x-k*y for x,y in zip([0]+basis,basis+[0])]
        vals = [y-x for x,y in zip(vals,vals[1:])]
    return out

def sturm(g):
    g = sp.Poly.from_list(g[::-1],gens=t,domain=sp.QQ).sqf_part()
    seq = g.sturm()
    def V(vals):
        s = [sp.sign(v) for v in vals if v]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return g.degree(), V([f.LC()*(-1)**f.degree() for f in seq]), V([f.eval(0) for f in seq])

def disc(g):
    e,d,c,b,a = g
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    v,r = divmod(4*I**3-J**2,27)
    assert r==0
    return v

def discgrid(A,D):
    width = 6*(len(A[0])-1)+1
    L = max(sum(map(abs,a))+sum(map(abs,d)) for a,d in zip(A,D))
    bits = 6*L.bit_length()+22
    R = 1<<bits
    z = disc([ev(a,R)+(ev(d,R)<<(bits*width)) for a,d in zip(A,D)])
    c = []
    for _ in range(7*width):
        n = z & (R-1)
        if n>=R//2:
            n -= R
        c.append(n)
        z = (z-n)>>bits
    assert z==0
    return c

# In a nested chain a j-in-d incidence costs at most j(d-j)
# in q-degree, so all flag polynomials have degree <= binom(7,2).
# The additional rank-two factor only introduces the parameter m.
samples = [(both(q,2),both(q,3)) for q in range(3,25)]
extra = both(31,11)
binary = both(2,2),both(2,3)
for i,name in enumerate(("Q != 0","all affine plus isotropic infinity")):
    A = [interpolate([a[i][k] for a,b in samples]) for k in range(5)]
    D = [interpolate([b[i][k]-a[i][k] for a,b in samples]) for k in range(5)]
    assert [ev(a,28)+9*ev(d,28) for a,d in zip(A,D)] == extra[i]
    scale = lcm(*(v.denominator for p in A+D for v in p))
    A,D = [[list(map(int,[v*scale for v in p])) for p in group] for group in (A,D)]
    print(name,"q>=3 polynomial scale:",scale)
    a2,b2 = binary[0][i],binary[1][i]
    for label,a,d in (("q>=3",A,D),("q=2",[[v] for v in a2],
                                      [[y-x] for x,y in zip(a2,b2)])):
        coeff = discgrid(a,d)
        base = [p[0] for p in a]
        assert disc(base)==coeff[0]
        print(label,"disc positive/negative terms, constant:",sum(v>0 for v in coeff),
              sum(v<0 for v in coeff),coeff[0],"; base Sturm:",sturm(base))
        print("endpoint coeffs nonnegative, constants positive:",
              all(min(a[k]+d[k])>=0 and a[k][0]>0 for k in (0,4)))
    print("q=2: G2 and G3-G2:",a2,[y-x for x,y in zip(a2,b2)])
    for q in (2,3,5):
        row = []
        for m in (q*q-q+1,q*q+1,q*q+q+1):
            g = ([x+(m-2)*(y-x) for x,y in zip(a2,b2)] if q==2 else
                 [ev(a,q-3)+(m-2)*ev(d,q-3) for a,d in zip(A,D)])
            row.append((m,sturm(g)))
        print("q,m and exact root counts:",q,row)
```
