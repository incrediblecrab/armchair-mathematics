```python
from math import comb, prod
from fractions import Fraction
from functools import cache
from collections import Counter
import sympy as sp

# Polynomials in t, ascending integer coefficients.
def plus(terms):
    out = [0]
    for n, p in terms:
        if len(p) > len(out):
            out.extend([0] * (len(p) - len(out)))
        for i, a in enumerate(p):
            out[i] += n*a
    while len(out) > 1 and not out[-1]:
        out.pop()
    return tuple(out)

def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return tuple(out)

# Propositions 4.6-4.7: weights for a rank gap before the augmented
# endpoint, or for the final gap before the ordinary dual Chow endpoint.
@cache
def w(g, final=False):
    n = g-int(final)
    return tuple((-1)**(g+1+i)*comb(n-i, i) for i in range(n//2+1))

@cache
def boolean(j):
    if not j:
        return (1,)
    return plus((comb(j,i), mul(boolean(i), w(j-i))) for i in range(j))

# Upper continuation from a whole-leg flat on r-g legs, of rank r-g+1.
@cache
def whole(g):
    return plus([(1,w(g-1,True))] + [
        (comb(g,h),mul(w(g-h),whole(h))) for h in range(2,g)])

@cache
def system(r):
    # G_0 = sum_j c[j] e_j(m). Group a chain by its last partial
    # transversal, then its first union of whole legs (if there is one).
    c = []
    for j in range(r):
        g = r-j
        up = plus([(1,w(g,True))] + [
            (comb(g,h),mul(w(g-h+1),whole(h)))
            for h in range(2,g+1) if r-h >= 1])
        c.append(mul(boolean(j),up))
    # New hyperplane U_{r-1,r} replaces r Boolean hyperplanes.
    delta = plus([(-r,boolean(r-1))] + [
        (comb(r,j),mul(boolean(j),w(r-1-j))) for j in range(r-1)])
    return c,delta

def elementary(m):
    e = [1]+[0]*len(m)
    for n in m:
        for i in range(len(m),0,-1):
            e[i] += n*e[i-1]
    return e

def pencil(m):
    c,delta = system(len(m))
    return plus(zip(elementary(m),c)),delta

# Independent baseline and tightening calculation using flag counts and
# the subset Mobius transform in Theorem 4.9, not the gap recurrence.
def flags(m,k):
    r = len(m)
    e = elementary(m)
    top = 1 << (r-2)
    beta = []
    def inside(a):
        return prod(comb(j,i) for i,j in zip(a,a[1:]))
    for mask in range(2*top):
        ranks = [j for j in range(1,r) if mask & (1 << (j-1))]
        count = 0
        for cut in range(len(ranks)+1):
            a = ranks[:cut]
            j = a[-1] if a else 0
            ways = e[j]*inside(a)
            for s in ranks[cut:]:
                h = s-1
                if h < max(j,1):
                    ways = 0
                    break
                ways *= comb(r-j,h-j)
                j = h
            count += ways
        if mask & top:
            a = ranks[:-1]
            j = a[-1] if a else 0
            count -= k*(r-j-1)*comb(r,j)*inside(a)
        beta.append(count)
    for i in range(r-1):
        bit = 1 << i
        for mask in range(2*top):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    G = [0]*((r-1)//2+1)
    for S in range(top):
        if not (S & (S << 1)):
            G[S.bit_count()] += beta[(2*top-1)^S]
    return tuple(G)

t = sp.Symbol("t")
def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(p):
    P = sp.Poly.from_list(p[::-1],t,domain=sp.QQ)
    sf = P.sqf_part()
    seq = sf.sturm()
    left = variations([sp.sign(f.LC())*(-1)**f.degree() for f in seq])
    right = variations([sp.sign(f.TC()) for f in seq])
    return int(sf.degree()),left,right

for r in (9,10,11,12):
    m = tuple(2+(i*i+2*i)%7 for i in range(r))
    K = prod(m)//max(m)
    a,b = pencil(m)
    for k in (0,1,K//2,K):
        assert flags(m,k) == plus([(1,a),(k,b)]), (r,m,k)
    if r == 9:
        print("mixed example m,K,G0,delta:",m,K,a,b)
print("independent flag comparisons passed",flush=True)

counts = Counter()
for r in range(9,17):
    cases = [(2,)*r, tuple(2+(3*i+i*i)%11 for i in range(r))]
    for m in cases:
        K = prod(m)//max(m)
        a,b = pencil(m)
        ks = range(K+1) if r == 9 and max(m)==2 else sorted({0,1,K//4,K//2,3*K//4,K-1,K})
        for k in ks:
            p = plus([(1,a),(k,b)])
            d,L,R = sturm(p)
            counts[r,d,L,R] += 1
            if L-R != d or p[0] <= 0:
                print("STURM LEAD",m,k,p,(d,L,R),flush=True)
    if r == 9:
        print("binary rank-nine G0,delta:",pencil((2,)*r))
print("exact Sturm histogram (rank,squarefree degree,V(-inf),V(0)):",dict(counts),flush=True)

# Stronger test: unbounded q. At a box vertex let s legs equal q=2+z,
# the others 2. At k=0, [z^i]G = C(s,i)T_i. At k=K the coefficient
# divided by C(s,i) is T_i + (1-i/s)*2^(r-1-i)*delta.
# This is between T_i and its s=r value. Thus it suffices to find
# common separators for the coefficient polynomials at the two
# ALL-EQUAL endpoints, with z symbolic, to cover every box and k.
def blocks(r):
    c,b = system(r)
    result = []
    for i in range(r):   # degree r in z vanishes at both endpoints
        Ti = plus((comb(r-i,j-i)*2**(j-i),c[j]) for j in range(i,r))
        result.extend([Ti,plus([(r,Ti),((r-i)*2**(r-1-i),b)])])
    return result

def at(p,x):
    a,b = x.numerator,x.denominator
    v = p[-1]
    power = 1
    for u in reversed(p[:-1]):
        power *= b
        v = v*a+power*u
    return v

def separators(r):
    ps = blocks(r)
    d = (r-1)//2
    if not all(len(p)==d+1 and p[-1]>0 and p[0]>0 for p in ps):
        return None, "degree or endpoint sign"
    # Only integer homogeneous evaluations certify signs; the grid
    # locates separators and is not used to approximate root counts.
    for density in (4,16,64):
        grid = sorted({-Fraction(density+j,density)*Fraction(2)**h
                       for h in range(-r-3,5) for j in range(density)})
        chosen = []
        want = (-1)**(d-1)
        for x in grid:
            if all(want*at(p,x)>0 for p in ps):
                chosen.append(x)
                want = -want
                if len(chosen)==d-1:
                    mins = [min(p[-1] for p in ps)]
                    mins += [min((-1)**(d-j)*at(p,x) for p in ps)
                             for j,x in enumerate(chosen,1)]
                    mins.append(min(p[0] for p in ps))
                    return chosen,mins
    return None, ("grid exhausted",len(chosen),d-1)

passed = []
for r in list(range(9,37))+[40,48,56,64]:
    sep,detail = separators(r)
    if sep is None:
        print("no global coefficient certificate",r,detail,flush=True)
    else:
        passed.append(r)
        if r in (9,10,11,16,24,36,48,64):
            print("certified rank",r,"separators",','.join(map(str,sep)),
                  "minima", detail if r<=11 else "all strictly positive",flush=True)
print("all leg sizes and every tightening k certified in ranks:",passed)
```
