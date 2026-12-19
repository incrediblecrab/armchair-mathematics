```python
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import comb
import sympy as S

# Compute generic signed layers of each degree-nine corner separately.
# Q_j(q,q^k) = q*(1-q)^10*A_j, where A_j is the corner from turn 1.
q, t = S.symbols("q t")
tau, sigma = (4,3,2), (3,3,2)
h = len([1 for row in tau for _ in range(row)]) + 1

def pack(pairs):
    c = Counter()
    for x, e in pairs:
        assert x != (0,0)
        c[x] += e
    return tuple(sorted((x,e) for x,e in c.items() if e))

def mul(*fs):
    return pack(p for f in fs for p in f)

def cells(a):
    return ((i,j) for i,r in enumerate(a) for j in range(r))

def ht(a,j):
    return sum(r > j for r in a)

def uv(a,i,j):
    arm, leg = a[i]-1-j, ht(a,j)-1-i
    return (arm,leg+1), (arm+1,leg)

def b(a,i,j,e):
    u,v = uv(a,i,j)
    return ((u,e),(v,-e))

@cache
def psi(a,z):
    return pack(p for i,j in cells(z)
                if a[i] > z[i] and ht(a,j) == ht(z,j)
                for p in (*b(z,i,j,1),*b(a,i,j,-1)))

@cache
def paths(a,w):
    if len(a) > len(w) or sum(a) != sum(w):
        return {}
    if not w:
        return {():1}
    c = Counter()
    for zz in product(*(range(v,u+1) for u,v in zip(a,a[1:]+(0,)))):
        z = tuple(x for x in zz if x)
        if sum(z) != sum(a)-w[-1] or len(z) >= len(w):
            continue
        for g,v in paths(z,w[:-1]).items():
            c[mul(psi(a,z),g)] += v
    return dict(c)

def corner(i):
    j = tau[i]-1
    xi = tau[:i]+(j,)+tau[i+1:]
    pairs = []
    for r,s in cells(tau):
        pairs.append((uv(tau,r,s)[1],1))
        if s == j:
            pairs.extend(b(tau,r,s,1))
    for r,s in cells(xi):
        pairs.extend(b(xi,r,s,1))
        if s == j:
            pairs.extend(b(xi,r,s,-1))
    f = pack(pairs)
    c = Counter()
    for pi in permutations(range(len(sigma))):
        sign = (-1)**sum(x>y for z,x in enumerate(pi) for y in pi[z+1:])
        w = tuple(sigma[z]-z+p for z,p in enumerate(pi))
        if min(w) >= 0:
            for g,v in paths(xi,w).items():
                c[mul(f,g)] += sign*v
    return {g:v for g,v in c.items() if v}

one = S.Poly(1,q,t,domain=S.ZZ)
zero = S.Poly(0,q,t,domain=S.ZZ)
@cache
def binom_factor(key):
    a,b = key
    return S.Poly(1-q**a*t**b,q,t,domain=S.ZZ)

def combine(terms):
    ds = [(dict(g),v) for g,v in terms.items()]
    keys = sorted(set().union(*(g for g,_ in ds)))
    common = {x:min(g.get(x,0) for g,_ in ds) for x in keys}
    P = zero
    for g,v in ds:
        T = one*v
        for x in keys:
            e = g.get(x,0)-common[x]
            if e:
                T *= binom_factor(x)**e
        P += T
    P *= S.Poly(q-t,q,t,domain=S.ZZ)
    den = one
    for x,e in common.items():
        if e > 0:
            P *= binom_factor(x)**e
        elif e < 0:
            den *= binom_factor(x)**(-e)
    Q,rem = P.div(den)
    if not rem.is_zero:
        print("uncancelled denominator:", S.factor(S.cancel(P.as_expr()/den.as_expr()).as_numer_denom()[1]))
        return None
    assert P == Q*den
    return Q

@cache
def kernel(d):
    return comb(d+h-1,h-1) if d >= 0 else 0

def certify(Q):
    layers = [(int(i),int(l),int(v)) for (i,l),v in Q.terms()]
    U,V = Q.degree(q), Q.degree(t)
    # This guarantees divisibility by (1-q)^h at every specialization.
    for a in range(h):
        for b in range(h-a):
            assert sum(v*comb(i,a)*comb(l,b) for i,l,v in layers) == 0
    def coeff(k,d):
        return sum(v*kernel(d-i-l*k) for i,l,v in layers)
    small = []
    for k in range(2,U+1):
        a = [coeff(k,d) for d in range(U+V*k+1)]
        nz = [d for d,v in enumerate(a) if v]
        small.append((k,(nz[0],nz[-1],min(a[nz[0]:nz[-1]+1])) if nz else ()))
        assert min(a) >= 0
    failures, checked = [], [0,0]
    def record(v,loc,kind):
        checked[kind] += 1
        if v<0:
            failures.append((loc,v))
    for j in range(V+1):
        for r in range(U+1):
            # For this band the contributing layers do not change with k>U.
            a = [coeff(k,j*k+r) for k in range(U+1,U+1+h)]
            for s in range(h):
                record(a[0],(j,r,s),0)
                a = [y-x for x,y in zip(a,a[1:])]
        # Gap: r=U+1+a, k=r+1+b. Use mixed forward differences.
        vals = {}
        for a in range(h):
            for b in range(h-a):
                r = U+1+a
                k = r+1+b
                vals[a,b] = coeff(k,j*k+r)
        for a in range(h):
            for b in range(h-a):
                v = sum((-1)**(a+b-x-y)*comb(a,x)*comb(b,y)*vals[x,y]
                        for x in range(a+1) for y in range(b+1))
                record(v,(j,"gap",a,b),1)
    print("bidegree", (U,V), "nonzero layers",len(layers),
          "direct (k,(first,last,min))",small, flush=True)
    print("Newton coefficients checked (edge,gap)",checked,
          "negative",len(failures),"first failures",failures[:5], flush=True)

for i in range(len(tau)):
    print("lift corner, column",tau[i], flush=True)
    Q = combine(corner(i))
    if Q is not None:
        print("Q factorization:",S.factor(Q.as_expr()),flush=True)
        certify(Q)
```
