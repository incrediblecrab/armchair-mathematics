```python
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import chain, combinations, product
from math import gcd
import sympy as sp

x = sp.symbols("x")
orders = (1, 2, 3, 4, 6)
mods = {k: sp.cyclotomic_poly(k,x,polys=True) for k in orders}

@cache
def col(k,j):
    r = sp.Poly(x**j,x).rem(mods[k])
    return tuple(int(r.nth(i)) for i in range(mods[k].degree()))

def ringvals(t):
    return [(a,b) for a,b in product(range(-2,3),repeat=2)
            if 0 < a*a+t*a*b+b*b <= 4]

V = {1:[(1,),(2,)], 2:[(1,),(2,)], 3:ringvals(-1), 4:ringvals(0), 6:ringvals(1)}

@cache
def eligible(c):
    if c == c[::-1] or abs(c[7])>18:
        return False
    a = [v << (8-i) for i,v in enumerate(c)]
    while len(a)>1:
        u,v = a[0],a[-1]
        if abs(u)<=abs(v):
            return False
        a = [u*a[i]-v*a[-1-i] for i in range(len(a)-1)]
        g = reduce(gcd,a)
        a = [w//g for w in a]
    f = sp.Poly.from_list(c[::-1],x,domain=sp.ZZ)
    return f.count_roots(-sp.oo,sp.oo)==0 and f.is_irreducible

allowed = defaultdict(set)
for bad in orders:
    good = tuple(k for k in orders if k!=bad)
    def flat(j):
        return tuple(v for k in good for v in col(k,j))
    size = len(flat(0))
    inv = sp.Matrix.hstack(*(sp.Matrix(flat(j)) for j in range(1,size+1))).inv()
    den = int(sp.ilcm(*(a.q for a in inv)))
    rows = [tuple(int(den*v) for v in inv.row(i)) for i in range(size)]
    def transform(v):
        return tuple(sum(a*b for a,b in zip(row,v)) for row in rows)
    base = tuple(a+b for a,b in zip(flat(0),flat(8)))
    slope = transform(flat(7))
    for vals in product(*(V[k] for k in good)):
        if 1 in good and 2 in good and vals[0]!=vals[1]:
            continue
        t = transform(tuple(a-b for a,b in zip(sum(vals,()),base)))
        for c7 in (range(-18,19) if size==6 else (0,)):
            v = tuple(a-c7*b for a,b in zip(t,slope))
            if any(a%den for a in v):
                continue
            c = (1,)+tuple(a//den for a in v)+((c7,) if size==6 else ())+ (1,)
            if eligible(c):
                allowed[c].add(bad)

assert len(allowed)==638
fs = sorted(allowed)
classmask = {k:sum(1<<j for j,c in enumerate(fs) if k in allowed[c]) for k in orders}
classmask[0] = sum(1<<j for j,c in enumerate(fs) if len(allowed[c])==5)

# The resultant bounds restrict non-prime-power-ratio pairs to h<207
# at both indices, and prime-power ratios to h(larger)<420.
primes = tuple(map(int,sp.primerange(2,841)))
data = {}
def generate(n,phi,ps,start):
    if n>1:
        data[n] = (2*phi//(1<<len(ps)),phi,ps)
    for i in range(start,len(primes)):
        p = primes[i]
        m,v = n*p,phi*(p-1)
        if 2*v >= 420*(2<<len(ps)):
            break
        while 2*v < 420*(2<<len(ps)):
            generate(m,v,ps+(p,),i+1)
            m *= p
            v *= p
generate(1,1,(),0)
ordinary = sorted(n for n,(h,_,_) in data.items() if h<207)
ordset = set(ordinary)
extra = set()
for m,(_,_,ps) in data.items():
    for p in ps:
        n = m
        while n%p==0:
            n //= p
            if n>1 and not (n in ordset and m in ordset):
                extra.add((n,m))
needed = sorted(ordset | {j for pair in extra for j in pair})
assert len(ordinary)==1484 and len(extra)==8074 and len(needed)==4042

# At all nodes represent a+b*z by (a,b); real nodes use the scalar
# subring. In the Mobius formula put x=z*(1+y) and keep the leading
# coefficient and the next coefficient divided by the leading coefficient.
tr = {1:0,2:0,3:-1,4:0,6:1}
one = (1,0)
zero = (0,0)
def mul(t,P,Q):
    a,b = P
    c,d = Q
    return a*c-b*d,a*d+b*c+t*b*d
def quotient(t,P,Q):
    a,b = Q
    N = a*a+t*a*b+b*b
    c,d = mul(t,P,(a+t*b,-b))
    assert N>0 and c%N==0 and d%N==0
    return c//N,d//N

node_constants = {}
for k in orders:
    t = tr[k]
    z = one if k==1 else (-1,0) if k==2 else (0,1)
    w = one
    for j in range(1,k):
        w = mul(t,w,z)
        A = (w[0]-1,w[1])
        node_constants[k,j] = (A,quotient(t,(12*w[0],12*w[1]),A))

def values(n,terms,k):
    t = tr[k]
    num = den = one
    u=v=e=0
    for d,sign in terms:
        j = d%k
        if not j:
            A = (d,0)
            e += sign
            u += sign*6*(d-1)
        else:
            A,(a,b) = node_constants[k,j]
            u += sign*d*a
            v += sign*d*b
        if sign==1:
            num = mul(t,num,A)
        else:
            den = mul(t,den,A)
    assert e==int(n==k)
    val = quotient(t,num,den)
    if e:
        return zero,val
    return val,quotient(t,mul(t,val,(u,v)),(12,0))

profiles = {}
for n in needed:
    if n in data:
        _,phi,ps = data[n]
    else:
        phi,ps = int(sp.totient(n)),tuple(map(int,sp.factorint(n)))
    terms = [(n,1)]
    for p in ps:
        terms += [(d//p,-s) for d,s in terms]
    vs,ds = zip(*(values(n,terms,k) for k in orders))
    badmask = sum(1<<i for i,(k,(a,b)) in enumerate(zip(orders,vs))
                  if a*a+tr[k]*a*b+b*b != 1)
    profiles[n] = phi,badmask,vs,ds
    if n<=80 or n in (170,1001,2520):
        P = sp.cyclotomic_poly(n,x,polys=True)
        for k,r,s in zip(orders,vs,ds):
            for actual,expect in [(P,r),(P.diff()*sp.Poly(x,x),s)]:
                R = actual.rem(mods[k])
                assert (int(R.nth(0)),int(R.nth(1)))==expect

# Exact local divisor enumeration restricted to the reconstructed F-values.
# Bit j represents the j-th distinct F. The divisibility condition is
# integral divisibility of T*conj(F) by N(F) in both coordinates.
fv = {k:defaultdict(int) for k in orders}
for j,c in enumerate(fs):
    for k in orders:
        R = tuple(sum(c[l]*col(k,l)[i] for l in range(9)) for i in range(len(col(k,0))))
        a,b = (R+(0,))[:2]
        N = a*a+tr[k]*a*b+b*b
        assert N>0
        fv[k][(a,b,N)] |= 1<<j

@cache
def divisor_mask(k,u,v):
    mask = 0
    for (a,b,N),bits in fv[k].items():
        if (u*(a+tr[k]*b)+v*b)%N==0 and (v*a-u*b)%N==0:
            mask |= bits
    return mask

pairs = Counter()
with_F = Counter()
factor_pairs = Counter()
distinctF = defaultdict(int)
equal = multiple = 0
for n,m in chain(combinations(ordinary,2),extra):
    d1,b1,r1,s1 = profiles[n]
    d2,b2,r2,s2 = profiles[m]
    if d1==d2:
        equal += 1
        continue
    bad = b1|b2
    if bad & (bad-1):
        multiple += 1
        continue
    sums = tuple((a+c,b+d) for (a,b),(c,d) in zip(r1,r2))
    for i,r in enumerate(sums):
        if r==zero:
            bad |= 1<<i
    if bad & (bad-1):
        multiple += 1
        continue
    k = orders[bad.bit_length()-1] if bad else 0
    iszero = bool(k and sums[bad.bit_length()-1]==zero)
    label = (k,"zero" if iszero else "nonzero")
    pairs[label] += 1
    mask = classmask[k]
    for i,(ell,(u,v)) in enumerate(zip(orders,sums)):
        if u==v==0:
            (a,b),(c,d) = s1[i],s2[i]
            u,v = a+c,b+d
            assert (u,v)!=zero
        mask &= divisor_mask(ell,u,v)
        if not mask:
            break
    if mask:
        with_F[label] += 1
        factor_pairs[label] += mask.bit_count()
        distinctF[label] |= mask

assert sum(pairs.values())+multiple+equal == 1108460
print("Unequal-totient pairs classified by actual exceptional order; 0 means no exception.")
print("order, node status, pairs, pairs allowing an F locally, (F,pair) incidences, distinct local Fs")
for label in sorted(pairs):
    print(*label,pairs[label],with_F[label],factor_pairs[label],distinctF[label].bit_count())
print("Excluded equal-totient pairs:",equal,"unequal-totient pairs with >=2 exceptional nodes:",multiple)
```
