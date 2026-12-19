```python
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import product
from math import comb, gcd
from hashlib import sha256
import sympy as sp

x = sp.symbols("x")
orders = (1, 2, 3, 4, 6)
mods = {k: sp.cyclotomic_poly(k, x, polys=True) for k in orders}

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
    if c == c[::-1] or abs(c[7]) > 18:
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
assert [sum(k in nodes for nodes in allowed.values()) for k in orders]==[242,242,60,50,60]

def measure_witness(c):
    for s in range(7):
        for k,a in enumerate(c):
            if abs(a)*10**(1<<s)>comb(8,k)*13**(1<<s):
                return s,k,a
        c = tuple(sum((-1)**i*c[i]*c[2*k-i] for i in
                      range(max(0,2*k-8),min(8,2*k)+1)) for k in range(9))
    raise AssertionError("M>13/10 not certified")

assert 13**191 > 10**191 * 2**72
assert 13**404 > 10**404 * 2**72 * 841**8
assert 13*841**8 > 10*843**8
primes = tuple(map(int,sp.primerange(2,841)))
data = {}
def generate(n,phi,ps,start):
    if n>1:
        data[n] = (2*phi//(1<<len(ps)),ps)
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
ordinary = sorted(n for n,(h,_) in data.items() if h<207)
ratio = set()
for m,(_,ps) in data.items():
    for p in ps:
        n = m
        while n%p==0:
            n //= p
            if n>1:
                ratio.add((n,m))
needed = sorted(set(ordinary) | {j for pair in ratio for j in pair})
assert (len(ordinary),len(ratio),max(needed))==(1484,13619,62790)

def mobius_terms(n):
    ps = data[n][1] if n in data else tuple(map(int,sp.factorint(n)))
    terms = [(n,1)]
    for p in ps:
        terms += [(d//p,-s) for d,s in terms]
    return (tuple(d for d,s in terms if s==1),tuple(d for d,s in terms if s==-1))

Mterms = {n:mobius_terms(n) for n in needed}
ds = sorted({d for aa in Mterms.values() for terms in aa for d in terms})
def specialization(c):
    for b in range(14,1500):
        v = sum(a*b**k for k,a in enumerate(c))
        for q in sorted(map(int,sp.factorint(v)),reverse=True):
            if q>10**7 and sp.n_order(b,q)>needed[-1]:
                return b,q
    raise ArithmeticError(("no specialization",c))

@cache
def cyclo(n):
    return sp.cyclotomic_poly(n,x,polys=True)

@cache
def node_info(n,k):
    P = cyclo(n)
    return P.rem(mods[k]),P.diff().rem(mods[k])

def unit(P,k):
    a = int(P.nth(0))
    if k<=2:
        return abs(a)==1
    b = int(P.nth(1))
    return a*a+{3:-1,4:0,6:1}[k]*a*b+b*b==1

def divides_at_node(F,T,k):
    # Enumerate local divisors among reconstructed F-values. The product
    # T*conj(F) must have both coordinates divisible by N(F).
    a,b = int(F.nth(0)),int(F.nth(1))
    u,v = int(T.nth(0)),int(T.nth(1))
    if k<=2:
        return u%a==0
    t = {3:-1,4:0,6:1}[k]
    N = a*a+t*a*b+b*b
    return (u*(a+t*b)+v*b)%N==0 and (v*a-u*b)%N==0

def horner_rem(P,c):
    a = [0]*8
    for v in P.all_coeffs():
        t = a[-1]
        a = [int(v)-t*c[0]]+[a[j-1]-t*c[j] for j in range(1,8)]
    return tuple(a)

allmods = Counter()
local = Counter()
localpass = Counter()
exacts = []
examples = []
digest = sha256()
for i,c in enumerate(sorted(allowed),1):
    w = measure_witness(c)
    b,q = specialization(c)
    powers = {d:(pow(b,d,q)-1)%q for d in ds}
    assert all(powers.values())
    val = {}
    for n,(num,denom) in Mterms.items():
        a = u = 1
        for d in num:
            a = a*powers[d]%q
        for d in denom:
            u = u*powers[d]%q
        val[n] = a*pow(u,-1,q)%q
    by = defaultdict(list)
    candidates = set()
    for m in ordinary:
        candidates.update((n,m) for n in by.get(-val[m]%q,()))
        by[val[m]].append(m)
    candidates.update((n,m) for n,m in ratio if (val[n]+val[m])%q==0)
    allmods[len(candidates)] += 1
    digest.update((repr((c,w,b,q,sorted(candidates)))+"\n").encode())
    for n,m in sorted(candidates):
        P,Q = cyclo(n),cyclo(m)
        S = P+Q
        delta = abs(P.degree()-Q.degree())
        f = sp.Poly.from_list(c[::-1],x,domain=sp.ZZ)
        bad = []
        for k in orders:
            U,DU = node_info(n,k)
            T,DT = node_info(m,k)
            if not (unit(U,k) and unit(T,k)) or (T+U).is_zero:
                bad.append((k,T+U,DT+DU))
        if not bad:
            label = "ordinary"
            compatible = len(allowed[c])==5
        elif len(bad)==1:
            k,T,DT = bad[0]
            label = (k,"zero" if T.is_zero else "nonzero")
            if T.is_zero and delta:
                assert not DT.is_zero
            compatible = k in allowed[c] and divides_at_node(f.rem(mods[k]),DT if T.is_zero else T,k)
        else:
            label = "multiple exceptional nodes"
            compatible = False
        local[label] += 1
        if compatible:
            localpass[label] += 1
        r = horner_rem(S,c)
        if not any(r):
            if delta:
                C = S.gcd(sp.Poly(x**delta-1,x))
            else:
                C = sp.Poly(1,x)
                for g,e in S.factor_list()[1]:
                    if g.is_cyclotomic:
                        C *= g**e
            cert = (n,m,c,C.factor_list(),S.exquo(C).factor_list())
            exacts.append(cert)
            print("EXACT HIT:",cert,flush=True)
        elif len(examples)<5:
            j = next(j for j,v in enumerate(r) if v)
            examples.append((n,m,c[1:-1],label,j,r[j]%65537))
    if i%160==0:
        print("factors completed:",i,flush=True)

print("Distinct indices evaluated per factor:",len(needed))
print("Ordinary pairs:",comb(len(ordinary),2),"prime-power pairs:",len(ratio),
      "overlap:",sum(m in set(ordinary) and n in set(ordinary) for n,m in []) if False
      else len(ratio & {(n,m) for n,m in ratio if n in val and m in val and n in frozenset(ordinary) and m in frozenset(ordinary)}))
print("Number of modular pair collisions per factor (histogram):",dict(sorted(allmods.items())))
print("Modular collisions by actual node class:",dict(local))
print("After candidate-node and local divisor tests:",dict(localpass))
print("Sample rejected collisions (n,m,inner ascending coefficients,class,coefficient index,remainder coefficient mod 65537):",examples)
print("Specialization transcript SHA-256:",digest.hexdigest())
print("Exact divisors in either class or its searched superset:",exacts)
```
