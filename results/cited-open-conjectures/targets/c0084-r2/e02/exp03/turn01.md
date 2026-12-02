```python
from itertools import product
from functools import cache
from collections import Counter

O = (0, 0, 0)
B = (3, 2, 1)  # interior alcove point in units of 1/8
D = ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),
     (1,0,1),(1,0,-1),(0,1,1),(0,1,-1))
weights = [(a,b,c) for a in range(6) for b in range(a+1) for c in range(b+1)]

def s(i, h, scale):
    x,y,z = h
    return ((scale-x,y,z),(y,x,z),(x,z,y),(x,y,-z))[i]

@cache
def length(h):
    x,y,z = h
    return sum(abs(v//8) for v in (2*x,2*y,2*z,x+y,x-y,x+z,x-z,y+z,y-z))

def center(mu):
    return tuple(-8*m-b for m,b in zip(mu,B))  # t_{-mu} w0

def word(h):
    out = []
    while h != B:
        i = next(i for i in range(4) if length(s(i,h,8)) < length(h))
        out.append(i)
        h = s(i,h,8)
    return tuple(out)

def subpositions(h, W):
    pos = []
    for j,i in enumerate(W,1):
        g = s(i,h,8)
        if length(g) < length(h):
            pos.append(j)
            h = g
    return tuple(pos) if h == B else None

def dominant(p):
    return tuple(sorted(map(abs,p), reverse=True))

def le(u,v):
    return all(sum(u[:i]) <= sum(v[:i]) for i in (1,2,3))

def linepoints(p,d,P):
    for k in range(-10,11):
        if k:
            z = tuple(p[i]+k*d[i] for i in range(3))
            if z in P:
                yield k,z

def profile(p,P):
    return tuple(sum(1 for _ in linepoints(p,d,P)) for d in D)

def refl(d,b):
    n = 2*sum(x*y for x,y in zip(d,b))
    h = sum(x*x for x in d)
    assert n % h == 0
    return tuple(y-(n//h)*x for x,y in zip(d,b))

W, ideals = {}, {}
cube = list(product(range(-5,6), repeat=3))
for v in weights:
    W[v] = word(center(v))
    assert len(W[v]) == length(center(v)) == 9+6*v[0]+4*v[1]+2*v[2]
    P = {O}
    for i in reversed(W[v]):
        P |= {s(i,p,1) for p in P}
    assert P == {p for p in cube if le(dominant(p),v)}
    ideals[v] = P
for u,v in product(weights, repeat=2):
    assert (subpositions(center(u),W[v]) is not None) == le(u,v)

stats = [Counter() for _ in range(6)]
first_rise = best = failure = None
for v in weights[1:]:
    C = stats[v[0]]
    C['tops'] += 1
    P, ell = ideals[v], len(W[v])
    prof = {u:profile(tuple(-x for x in u),P) for u in weights if le(u,v)}
    q = {u:9+sum(prof[u])-ell for u in prof}
    assert min(q.values()) == q[v] == 0
    for u in q:
        if u == O or u == v:
            continue
        C['strict_nonzero_bases'] += 1
        C['zero_bases'] += int(q[u] == 0)
        higher = [n for n in q if n != u and le(u,n)]
        rises = [n for n in higher if q[n] > q[u]]
        C['comparable_triples'] += len(higher)
        C['strict_degree_rises'] += len(rises)
        if rises and first_rise is None:
            n = rises[0]
            first_rise = (v,u,n,ell,prof[u],prof[n],q[u],q[n])
        if q[u] or not rises:
            continue
        C['zero_bases_with_rise'] += 1
        C['zero_to_positive_triples'] += len(rises)
        p = tuple(-x for x in u)
        eligible = []
        for d in D:
            for k,z in [(0,p), *linepoints(p,d,P)]:
                def image(b):
                    return tuple(8*a-f for a,f in zip(z,refl(d,b)))
                h = image(B)
                l = length(h)
                if k == 0:
                    assert l < length(center(u))
                if l <= length(center(u)):
                    continue
                if all(length(image(s(i,B,8))) < l for i in (1,2,3)):
                    assert subpositions(h,W[v]) is not None
                    degree = 9+sum(profile(z,P))
                    assert degree == ell+q[dominant(z)]
                    eligible.append((d,k,z,l,degree))
        n = rises[0]
        record = dict(lam=v,mu=u,nu=n,top_length=ell,mu_profile=prof[u],
                      nu_profile=prof[n],word_lambda=W[v],word_nu=W[n],
                      mu_in_nu=subpositions(center(u),W[n]),
                      nu_in_lambda=subpositions(center(n),W[v]),
                      eligible_direction_step_point_length_degree=eligible)
        count = sum(row[-1] > ell for row in eligible)
        C['bases_without_defective_eligible_neighbor'] += int(count == 0)
        if best is None or count < best[0]:
            best = (count,record)
        if not count and failure is None:
            failure = record

for a,C in enumerate(stats[1:],1):
    print("a =",a,dict(C))
print("TOTAL",dict(sum(stats,Counter())))
print("first strict rise (lambda,mu,nu,length,profiles,defects):",first_rise)
print("fewest defective eligible neighbors among zero-base rises:",best)
print("counterexample:",failure)
```
