```python
import sympy as s
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb, factorial, lcm

X,Y,Z,t,z = s.symbols("X Y Z t z")
V = (X,Y,Z)

@lru_cache(None)
def insert_monomial(e,r):
    if r == 0:
        return {e:1}
    if not any(e):
        return {}
    j = next(i for i in range(3) if e[i])
    f = list(e)
    f[j] -= 1
    out = Counter()
    for k,c in insert_monomial(tuple(f),r).items():
        g = list(k)
        g[j] += 1
        out[tuple(g)] += c
    for i in range(3):
        if i != j:
            f[i] += 1
    out.update(insert_monomial(tuple(f),r-1))
    return dict(out)

@lru_cache(None)
def F(p):
    if not p:
        return {(1,0,0):1}
    out = Counter()
    for e,a in F(p[:-1]).items():
        for k,b in insert_monomial(e,p[-1]).items():
            out[k] += a*b
    return dict(out)

@lru_cache(None)
def Q(p):
    odd = sum(p)%2
    assert all(tuple(i%2 for i in e)==(1-odd,odd,odd) for e in F(p))
    return s.Poly.from_dict({tuple(i//2 for i in e):a for e,a in F(p).items()},V)

# Reconstruct the discriminant over ZZ from integer evaluations.
# Total degree d and monicity in t imply deg_z(discriminant) <= d(d-1).
def discriminant_coeffs(rows,d):
    m = d*(d-1)
    start = -(m//2)
    def disc_at(v):
        c = [sum(a*v**k for k,a in row) for row in rows]
        return int(s.Poly.from_list(c[::-1],t).discriminant())
    vals = [disc_at(start+i) for i in range(m+1)]
    newton = []
    for k in range(m+1):
        a,b = divmod(vals[0],factorial(k))
        assert not b
        newton.append(a)
        vals = [j-i for i,j in zip(vals,vals[1:])]
    h = [newton[-1]]
    for k in range(m-1,-1,-1):
        c = -(start+k)
        h = [c*h[0]+newton[k]]+[h[j-1]+c*h[j] for j in range(1,len(h))]+[h[-1]]
    while h and not h[-1]:
        h.pop()
    v = start+m+1
    assert sum(a*v**i for i,a in enumerate(h)) == disc_at(v)
    return h

# Exact Bernstein positivity certificates on four compact charts:
# z = +/-v or +/-1/v, 0 <= v <= 1.
@lru_cache(None)
def bernstein_matrix(d):
    L = lcm(*(comb(d,k) for k in range(d+1)))
    return [[comb(i,k)*(L//comb(d,k)) for k in range(i+1)] for i in range(d+1)]

def unit_cert(h):
    d = len(h)-1
    b = [sum(u*v for u,v in zip(row,h)) for row in bernstein_matrix(d)]
    work = [(b,0)]
    leaves = maxdepth = 0
    while work:
        b,k = work.pop()
        if b[0]<=0 or b[-1]<=0 or k>18:
            return None
        if min(b)>=0:
            leaves += 1
            maxdepth = max(maxdepth,k)
            continue
        left,right = [],[]
        for j in range(d+1):
            left.append(b[0]<<(d-j))
            right.append(b[-1]<<(d-j))
            b = [a+c for a,c in zip(b,b[1:])]
        work.extend(((left,k+1),(right[::-1],k+1)))
    return leaves,maxdepth

def sturm(p):
    seq = p.to_field().sturm()
    signs = [1 if f.LC()>0 else -1 for f in seq]
    def var(a):
        return sum(i!=j for i,j in zip(a,a[1:]))
    return var([v*(-1)**f.degree() for v,f in zip(signs,seq)]),var(signs)

@lru_cache(None)
def pencil(terms):
    d = max(j for (i,j,k),a in terms)
    rows = [[] for _ in range(d+1)]
    for (i,j,k),a in terms:
        rows[j].append((k,int(a)))
    assert rows[-1]==[(0,1)]
    h = discriminant_coeffs(rows,d)
    f = sum(a*t**j*z**k for j,row in enumerate(rows) for k,a in row)
    if not h:
        f = s.Poly(f,t).sqf_part().as_expr()
        assert s.Poly(f,t).LC()==1
        d = s.degree(f,t)
        h = [int(a) for a in reversed(s.Poly(s.discriminant(f,t),z).all_coeffs())]
    leaves = depth = 0
    cuts = None
    if h[0]:
        hp = h if h[0]>0 else [-a for a in h]
        hm = [a*(-1)**i for i,a in enumerate(hp)]
        certs = [unit_cert(g) for g in (hp,hp[::-1],hm,hm[::-1])]
        if all(c is not None for c in certs):
            cuts = []
            leaves = sum(c[0] for c in certs)
            depth = max(c[1] for c in certs)
    if cuts is None:
        delta = s.Poly.from_list(h[::-1],z).sqf_part()
        eps = s.Rational(1,4)
        while True:
            cuts = [ab for ab,m in delta.intervals(eps=eps)] if delta.degree() else []
            if all(a[1]<b[0] for a,b in zip(cuts,cuts[1:])):
                break
            eps /= 4
    samples = ([cuts[0][0]-1]+[(a[1]+b[0])/2 for a,b in zip(cuts,cuts[1:])]
               +[cuts[-1][1]+1]) if cuts else [s.Integer(0)]
    for v in samples:
        g = s.Poly(f.subs(z,v),t)
        assert g.degree()==d and g.gcd(g.diff()).degree()==0
        lo,hi = sturm(g)
        if lo-hi!=d:
            return (d,len(cuts),leaves,depth,(v,g.all_coeffs(),lo,hi))
    return (d,len(cuts),leaves,depth,None)

def check(p):
    return pencil(tuple(Q(p).terms()))

def check_rows(p):
    result = []
    for i in range(Q(p).degree(X)+1):
        g = s.Poly(sum(a*t**j for (k,j,l),a in Q(p).terms() if k==i),t)
        if g.is_zero:
            continue
        h = g.sqf_part()
        lo,hi = sturm(h)
        result.append((i,g.degree(),h.degree(),lo-hi))
        if lo-hi<h.degree():
            print("CONJECTURE COUNTEREXAMPLE:",p,i,g.all_coeffs(),h.all_coeffs(),lo,hi,flush=True)
    return result

families = [(2,3,4),(1,4,5),(2,5,6),(3,4,7),(3,5,7),
            (1,2,3,7),(2,3,3,6),(2,3,5,6)]
prefixes = {p for f in families for p in permutations(f)}
prefixes.update((r,) for r in (8,12,16,18))
prefixes.update((r,1,2) for r in (8,11,14,17))
prefixes.update((2,1,r) for r in (8,11,14,17))
prefixes.update([(8,3,6,2),(2,6,3,8),(3,7,2,6),(6,2,7,3)])
hist = Counter()
discs = Counter()
seen_fail = set()
maxcert = (0,0,())
for p in sorted(prefixes,key=lambda p:(sum(p),p)):
    ext = p+(2,)
    b,a = check(p),check(ext)
    hist[sum(p)%2,b[-1] is None,a[-1] is None] += 1
    discs[a[0],a[1]] += 1
    maxcert = max(maxcert,(a[3],a[2],ext))
    for obj,result in ((p,b),(ext,a)):
        if result[-1] is not None and obj not in seen_fail:
            seen_fail.add(obj)
            print("UNSTABLE PENCIL:",obj,result,flush=True)
            for tail in [(),(1,),(2,),(3,),(1,2),(2,1),(2,2)]:
                print("rows",obj+tail,check_rows(obj+tail),flush=True)
print("prefix parity / stable before / stable after:",dict(hist))
print("post-pair degree / number of real discriminant cuts:",sorted(discs.items()))
print("distinct pencils:",pencil.cache_info().currsize,"deepest Bernstein certificate:",maxcert)
p = (2,1,17,2)
g = s.Poly(Q(p).as_expr().subs({X:1,Y:t,Z:0}),t)
print("reproducible high-degree example:",p,"pencil test",check(p),
      "z=0 descending coefficients",g.all_coeffs(),"Sturm variations",sturm(g))
```
