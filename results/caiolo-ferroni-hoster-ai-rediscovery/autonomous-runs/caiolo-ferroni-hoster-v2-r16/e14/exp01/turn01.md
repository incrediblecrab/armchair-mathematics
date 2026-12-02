```python
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb
import sympy as sp

# Polynomials are integer coefficient tuples in ascending powers of z=q-p.
def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def lin(terms):
    out = []
    for c, a in terms:
        if c and a:
            out.extend([0] * (len(a) - len(out)))
            for i, v in enumerate(a):
                out[i] += c*v
    return trim(out)

def mul(a, b):
    if not a or not b:
        return ()
    out = [0]*(len(a)+len(b)-1)
    for i, v in enumerate(a):
        if v:
            for j, w in enumerate(b):
                out[i+j] += v*w
    return trim(out)

def ev(a, z):
    v = 0
    for c in reversed(a):
        v = v*z+c
    return v

@cache
def gp(p, n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0:
        return 1
    return gp(p,n-1,k-1) + p**k*gp(p,n-1,k)

@cache
def gq(p, n, k):
    if not 0 <= k <= n:
        return ()
    if k == 0:
        return (1,)
    qk = tuple(comb(k,i)*p**(k-i) for i in range(k+1))
    return lin(((1,gq(p,n-1,k-1)), (1,mul(qk,gq(p,n-1,k)))))

@cache
def inside_W(p,s,h,j,b):
    if not (0 <= b <= min(j,h) and j <= s):
        return ()
    return lin((gp(p,h,b)*(-1)**i*p**comb(i,2)*gp(p,h-b,i),
                gq(p,s-b-i,j-b-i))
               for i in range(min(h-b,j-b)+1))

xs = (0,1,-1)
def D(g,x):
    return (-1)**g * sum(x**i for i in range(g+1))

@cache
def F(p,s,h,l):
    # Bottom entry of D^{-1} at this flat, evaluated at the three x's.
    if s+l == 0:
        return ((1,),)*3
    sums = [[],[],[]]
    for j in range(s+1):
        for k in range(l+1):
            g = s+l-j-k
            if g == 0:
                continue
            for b in range(min(h,j)+1):
                N = inside_W(p,s,h,j,b)
                a = gp(p,l,k)*p**((h-b)*k)
                for u,v in enumerate(F(p,j,b,k)):
                    sums[u].append((-D(g,xs[u])*a,mul(N,v)))
    return tuple(lin(t) for t in sums)

@cache
def outer(p,d,k):
    # Contribution before multiplying by [m-d:k]_p.
    sums = [[],[],[]]
    for j in range(min(d,4-k)+1):
        g = 5-j-k
        for b in range(j+1):
            N = inside_W(p,d,d,j,b)
            a = p**((d-b)*k)
            for u,v in enumerate(F(p,j,b,k)):
                x = xs[u]
                # Eliminate F(top) using F D = I, so H* = sum_proper F (U-D).
                sums[u].append((a*((-x)**g-D(g,x)),mul(N,v)))
    return tuple(lin(t) for t in sums)

def gamma(p,m,d):
    a,at1,c = (lin((gp(p,m-d,k),outer(p,d,k)[u])
                   for k in range(min(4,m-d)+1)) for u in range(3))
    b4 = lin(((1,at1),(-16,a),(-1,c)))
    assert all(v % 4 == 0 for v in b4)
    return a,tuple(v//4 for v in b4),c

@cache
def pure(p,m):
    # Independent flag-h computation, Theorem 4.9, for the q=p specialization.
    f = []
    for mask in range(16):
        n,v = m,1
        for i in (4,3,2,1):
            if mask & (1<<(i-1)):
                v *= gp(p,n,i)
                n = i
        f.append(v)
    def beta(t):
        return sum((-1)**((t^s).bit_count())*f[s] for s in range(16) if s&t == s)
    return beta(15),sum(beta(15^i) for i in (1,2,4)),beta(10)

Z = sp.Symbol("z")
def isolate(disc):
    # Return all positive real roots, as rational isolating intervals with multiplicities.
    assert disc[0] > 0
    if min(disc) >= 0:
        return []
    P = sp.Poly.from_list(list(reversed(disc)),gens=Z,domain=sp.ZZ)
    return P.intervals(inf=0)

primes = (2,3,5,7,11)
codims = (*range(11),15,25,40)
exps = (1,2,3,4,6,8,12,16,24,40)
cases = coeffpos = roots_found = neg_cases = power_hits = stronger = 0
first_bad = []
best = None
witness = None
for p,d,n in product(primes,range(2,13),codims):
    m = d+n
    if m < 5:
        continue
    a,b,c = gamma(p,m,d)
    assert (a[0],b[0],c[0]) == pure(p,m)
    b2, fourac = mul(b,b),lin(((4,mul(a,c)),))
    disc = lin(((1,b2),(-1,fourac)))
    cases += 1
    coeffpos += min(disc) >= 0
    stronger += min(lin(((1,b2),(-2,fourac)))) >= 0
    roots = isolate(disc)
    roots_found += bool(roots)
    sign, negative, left = 1, [], None
    for interval, mult in roots:
        if mult % 2:
            if sign == 1:
                left = interval
            else:
                negative.append((left,interval))
            sign *= -1
    if sign < 0:
        negative.append((left,None))
    if negative:
        neg_cases += 1
        if len(first_bad) < 4:
            first_bad.append(((p,m,d),negative))
        # Test all field powers up to the last root and the first power beyond.
        q,e = p,1
        while True:
            z = q-p
            if ev(disc,z) < 0:
                gv = tuple(ev(v,z) for v in (a,b,c))
                power_hits += 1
                print("COUNTEREXAMPLE (p,m,d,e,R), gamma, discriminant:",
                      (p,m,d,e,5),gv,ev(disc,z),flush=True)
                break
            if z > roots[-1][0][1]:
                break
            q,e = q*p,e+1
    for e in exps:
        z = p**e-p
        av,bv,cv = (ev(v,z) for v in (a,b,c))
        assert min(av,bv,cv) > 0
        num,den = bv*bv,4*av*cv
        if best is None or num*best[1] < best[0]*den:
            best = (num,den,p,m,d,e)
    if (p,m,d) == (2,6,3):
        witness = (a,b,c,disc)

print("R=5, primes",primes,"2<=d<=12, m=d+n>=5, n in",codims)
print("tuples; coefficientwise Delta>=0 in q-p; tuples with a root on [p,infty);",
      "tuples with negative intervals; tuples hitting a field power:",
      cases,coeffpos,roots_found,neg_cases,power_hits)
print("tuples also certifying B^2>=8AC coefficientwise:",stronger)
print("first negative intervals (endpoints specified by root brackets in z=q-p):",first_bad)
num,den,p,m,d,e = best
print("minimum sampled B^2/(4AC) over e in",exps,":",
      Fraction(num,den),"at (p,m,d,e) =",(p,m,d,e))
print("p=2,m=6,d=3: A,B,C,Delta in ascending powers of q-2:",witness)
```
