```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations
from math import comb, gcd, lcm
import sympy as sp

# Rebuild from scratch; no dependency on another turn's filesystem.
def paritymask(s):
    return sum(1 << x for x in range(16) if (x & s).bit_count() & 1)

quart = paritymask(15)
cub = [paritymask(15 ^ (1 << i)) for i in range(4)]
bins = defaultdict(list)
for t in range(65536):
    c = t.bit_count()
    if c == 2*(t & quart).bit_count():
        bins[tuple(c - 2*(t & s).bit_count() for s in cub)].append(t)
pool = {a | (b << 16) for ts in bins.values() for a in ts for b in ts}
assert len(pool) == 807980
swaps = [(1 << i, sum(1 << x for x in range(32) if ((x >> i) & 3) == 1))
         for i in range(4)]
reps = []
while pool:
    t = pool.pop()
    reps.append(t)
    todo = [t]
    while todo:
        a = todo.pop()
        for d, m in swaps:
            v = (a ^ (a >> d)) & m
            b = a ^ v ^ (v << d)
            if b in pool:
                pool.remove(b)
                todo.append(b)
assert len(reps) == 7576

def maximal(ss):
    ss = set(ss) - {0}
    return tuple(sorted(s for s in ss if not any(s != t and s & t == s for t in ss)))

def profile(t):
    c = [(t >> s) & 1 for s in range(32)]
    for i in range(5):
        for s in range(32):
            if s & (1 << i):
                c[s] -= c[s ^ (1 << i)]
    assert not any(c[s] for s in range(32) if s.bit_count() > 3)
    H = maximal(s for s in range(1,32) if c[s])
    a = [0,-1,0,0]
    g = [[0]*3 for _ in range(5)]
    for s, w in enumerate(c):
        if not w: continue
        j = s.bit_count()
        a[j] += w
        for i in range(5):
            if s & (1 << i): g[i][j-1] += w
    while a and not a[-1]: a.pop()
    while a and not a[0]: a = a[1:]
    while a and sum(a) == 0:
        b = a[:-1]
        for j in range(1,len(b)): b[j] += b[j-1]
        a = b
    if a:
        d = gcd(*a) * (1 if a[-1] > 0 else -1)
        a = [v//d for v in a]
    return H, tuple(a), tuple(map(tuple,g))

p = sp.symbols("p")
def frac(z):
    a,b = z.as_numer_denom()
    return Q(int(a),int(b))

@lru_cache(None)
def roots(a):
    F = sp.Poly(sum(c*p**j for j,c in enumerate(a)), p, domain=sp.QQ)
    out = []
    for z, m in F.ground_roots().items():
        if 0 < z < 1:
            out.append((frac(z),frac(z)))
        F = F.exquo(sp.Poly((p-z)**m, p, domain=sp.QQ))
    if F.degree() > 0:
        for (l,r),_ in F.intervals(inf=0, sup=1, eps=sp.Rational(1,2**20)):
            out.append((frac(l),frac(r)))
    return tuple(sorted(out))

@lru_cache(None)
def templates(H):
    seen = set()
    for r in range(1,len(H)+1):
        for hs in combinations(H,r):
            m = [sum((s>>i)&1 for s in hs) for i in range(5)]
            den = lcm(*(z for z in m if z))
            seen.add((sum(1<<i for i in range(5) if m[i]),
                      tuple(r*den//z if z else 0 for z in m), den))
    return sorted(seen,key=lambda x:(-x[0].bit_count(),x[2]))

def parts(k,d):
    if k == 1:
        yield (d,)
    else:
        for i in range(d+1):
            for rem in parts(k-1,d-i):
                yield (i,)+rem

def cert(v,D,H,extra):
    if sum(map(abs,v)) <= D: return "box"
    vv = tuple(x*x for x in v)
    if sum(vv) > D*D: return None
    active = sum(1<<i for i in range(5) if v[i])
    H = maximal(s & active for s in H)
    for s,w,d in templates(H):
        if active & ~s == 0 and sum(x*y for x,y in zip(w,vv)) <= d*D*D:
            return "uniform-subfamily"
    if not extra: return None
    I = [i for i in range(5) if v[i]]
    for d in range(2,33):
        if comb(d+len(H)-1,len(H)-1) > 16000: break
        for ns in parts(len(H),d):
            w = [sum(n for n,s in zip(ns,H) if s>>i&1) for i in I]
            if min(w) == 0: continue
            L = lcm(*w)
            if sum(d*(L//m)*vv[i] for i,m in zip(I,w)) <= L*D*D:
                return "weighted/"+str(d)
    return None

def interval_cert(H,g,l,r,extra=False):
    n = lcm(l.denominator,r.denominator)
    k,j = int(l*n),int(r*n)
    # Twice the three quadratic Bernstein controls, with denominator 2*n^2.
    V = [tuple(2*u*n*n+b*n*(i+h)+2*c*i*h for u,b,c in g)
         for i,h in ((k,k),(k,j),(j,j))]
    kinds = [cert(v,2*n*n,H,extra) for v in dict.fromkeys(V)]
    return "+".join(sorted(set(kinds))) if all(kinds) else None

def identity_cert(H,g,k=0,n=1):
    if interval_cert(H,g,Q(k,n),Q(k+1,n)): return True
    return n < 128 and identity_cert(H,g,2*k,2*n) and identity_cert(H,g,2*k+1,2*n)

counts = Counter()
root_counts = Counter()
uncertified = []
for t in reps:
    H,a,g = profile(t)
    active = sum(1<<i for i in range(5) if any(g[i]))
    bessel = not active or any(active & ~s == 0 for s in H)
    if not a:
        kind = "Bessel" if bessel else "Bernstein" if identity_cert(H,g) else "unresolved"
        counts["identity",kind] += 1
        if kind == "unresolved": uncertified.append((hex(t),H,a,g,"identity"))
        continue
    rs = roots(a)
    if not rs: counts["isolated","no interior root"] += 1
    for l,r in rs:
        root_counts[str(l) if l==r else f"{a} in ({l},{r})"] += 1
        kind = "Bessel" if bessel else interval_cert(H,g,l,r,True) or "unresolved"
        counts["isolated",kind] += 1
        if kind == "unresolved": uncertified.append((hex(t),H,a,g,str(l),str(r)))
print("labelled 807980; orbits",len(reps))
print("root multiplicities across orbits (distinct roots per orbit):",sorted(root_counts.items()))
print("certification:",sorted(counts.items()))
print("unresolved:",len(uncertified))
for row in uncertified: print(row)
```
