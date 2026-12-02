```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial
import numpy as np
import sympy as sp

z = sp.Symbol("z")
L = set(range(1, 11))

def balanced(edges, p):
    adj = [[] for _ in range(4)]
    for i, j, g in edges:
        g = g % p if p else Fraction(g)
        adj[i].append((j, g))
        adj[j].append((i, pow(g, -1, p) if p else 1/g))
    val = [None]*4
    b = 0
    for i in range(4):
        if val[i] is not None:
            continue
        val[i] = 1
        stack, ok = [i], True
        while stack:
            u = stack.pop()
            for v, g in adj[u]:
                a = val[u]*g
                if p:
                    a %= p
                if val[v] is None:
                    val[v] = a
                    stack.append(v)
                elif val[v] != a:
                    ok = False
        b += ok
    return b

def rank_profile(wings, p):
    # A single 12 point is distinguished only by its ranks with wing subsets.
    # Two distinct 12 points span the entire coordinate line.
    line = [(0, 1, i) for i in sorted(L)]
    cols = [[] for _ in range(12)]
    for mask in range(1 << len(wings)):
        W = [e for i, e in enumerate(wings) if mask >> i & 1]
        for col, extra in zip(cols, [[], line[:2]] + [[e] for e in line]):
            col.append(4-balanced(W+extra, p))
    empty, multi, *single = map(tuple, cols)
    return empty, multi, tuple(sorted(Counter(single).items()))

def gamma(c):
    a = list(c)
    D, out = len(a)-1, []
    for k in range(D//2+1):
        g = a[k]
        out.append(g)
        for j in range(D-2*k+1):
            a[k+j] -= g*comb(D-2*k,j)
    assert not any(a)
    return tuple(out)

def solve(profile):
    empty, multi, classes = profile
    w = (len(empty)-1).bit_length()
    ms = [m for sig,m in classes]
    n = sum(ms)+w
    shape = tuple(m+1 for m in ms) + (1 << w,)
    rk = np.broadcast_to(np.array(multi, dtype=np.int16), shape).copy()
    zero = (0,)*len(ms)
    rk[zero] = empty
    size = np.broadcast_to(np.array([i.bit_count() for i in range(1<<w)],
                                    dtype=np.int16), shape).copy()
    weight = np.ones(shape, dtype=np.int64)
    for i, (sig,m) in enumerate(classes):
        key = list(zero)
        key[i] = 1
        rk[tuple(key)] = sig
        axis = [1]*len(shape)
        axis[i] = m+1
        size += np.arange(m+1, dtype=np.int16).reshape(axis)
        weight *= np.array([comb(m,k) for k in range(m+1)]).reshape(axis)
    assert rk.flat[-1] == 4 and weight.sum() == 1<<n
    d = size-rk
    r = int(d.flat[-1])
    flat = np.ones(shape, dtype=bool)
    for i in range(len(ms)):
        f, a = np.moveaxis(flat,i,0), np.moveaxis(rk,i,0)
        f[1:] &= (a[1:] == a[:-1])
    for i in range(w):
        s = 1<<i
        f, a = flat.reshape(-1,2*s), rk.reshape(-1,2*s)
        f[:,s:] &= (a[:,s:] == a[:,:s])
    levels = [np.flatnonzero(flat & (d==j)) for j in range(r+1)]
    assert flat.flat[0] and flat.flat[-1]
    B = 1 << (2*n + factorial(n).bit_length()+3)
    Q = [(-1)**j*((B**(j+1)-1)//(B-1)) for j in range(r+1)]
    h = np.zeros(rk.size, dtype=object)
    for j, ids in enumerate(levels):
        h[ids] = (-B)**j
    for k in range(r):
        total = np.zeros(shape, dtype=object)
        total.ravel()[levels[k]] = h[levels[k]]
        for i,m in enumerate(ms):
            v = np.moveaxis(total,i,0)
            for j in range(m,0,-1):
                for a in range(j):
                    v[j] += comb(j,a)*v[a]
        for i in range(w):
            s = 1<<i
            v = total.reshape(-1,2*s)
            v[:,s:] += v[:,:s]
        for j in range(k+1,r+1):
            ids = levels[j]
            h[ids] -= Q[j-k]*total.ravel()[ids]
    a, coeff = int(h[-1]), []
    for j in range(r):
        b = (a+B//2)%B-B//2
        coeff.append(b)
        a = (a-b)//B
    assert a == 0
    mu = int(np.sum((weight*(1-2*((r+n-size)%2)))[d==0]))
    assert coeff[0] == mu
    return gamma(coeff)

def poly(v):
    return sp.Poly.from_list(v[::-1], gens=z, domain=sp.ZZ)

def euler(m):
    a = [1]
    for n in range(2,m+1):
        a = [(k+1)*(a[k] if k<len(a) else 0)
             + (n-k)*(a[k-1] if k else 0) for k in range(n)]
    return poly(gamma(a))

def var(s):
    v = [x for x in s if x]
    return sum(a!=b for a,b in zip(v,v[1:]))

def certify(v,n):
    G = poly(v)
    P = G.sqf_part().to_field()
    st = P.sturm()
    V = (var([sp.sign(f.LC())*(-1)**f.degree() for f in st]),
         var([sp.sign(f.eval(0)) for f in st]),
         var([sp.sign(f.LC()) for f in st]))
    signs, cur = [], sp.sign(G.LC())
    for _, mult in reversed(sp.polys.polytools.intervals([euler(n-5),G])):
        if 0 in mult:
            signs.append(0 if 1 in mult else cur)
        if mult.get(1,0)%2:
            cur = -cur
    return P.degree(), V, tuple(signs), P.degree()-(V[0]-V[1])

cache = {}
def test(wings, p):
    key = rank_profile(wings,p)
    if key not in cache:
        cache[key] = solve(key)
    return cache[key]

# Arbitrary distinct rational gains per support in the six-wing seed.
# A,B are the two sets of implied 12 gains from paths via 3 and via 4.
# A simple cycle only tests equalities within L, A, B or between two of them.
# Four labels inside and four outside L realize every possible Venn diagram.
labels = (1,2,3,4,11,12,13,14)
pairs = [set(a) for a in combinations(labels,2)]
reps = {}
for A,B in product(pairs,repeat=2):
    key = (len(A&L),len(B&L),len(A&B&L),len((A&B)-L))
    reps.setdefault(key,(sorted(A),sorted(B)))

qgroups = defaultdict(list)
for key,(A,B) in sorted(reps.items()):
    wings = ([(0,2,1)] + [(1,2,Fraction(1,a)) for a in A]
             + [(0,3,b) for b in B] + [(1,3,1)])
    qgroups[test(wings,0)].append(key)
print("Q ordered Venn profiles:", len(reps), "distinct gamma:",len(qgroups))
qcert = Counter()
for v,keys in sorted(qgroups.items()):
    c = certify(v,16)
    qcert[c] += len(keys)
    print("Q",keys,v, "FAIL" if c[-1] else "", flush=True)
print("Q certificates (sqfree degree, V, Euler signs, deficit):",dict(qcert))

# Every gain choice on the five single edges of K4 minus 12 normalizes
# on the tree 13,23,14; vertex scaling permutes the full F11* line.
fgroups = defaultdict(list)
for t,s in product(range(1,11),repeat=2):
    wings = [(0,2,1),(1,2,1),(0,3,1),(1,3,t),(2,3,s)]
    fgroups[test(wings,11)].append((t,s))
print("F11 normalized assignments:",100,"distinct gamma:",len(fgroups))
fcert = Counter()
for v,params in sorted(fgroups.items()):
    c = certify(v,15)
    fcert[c] += len(params)
    print("F11 multiplicity, first parameter, gamma:",
          len(params), params[0], v, "FAIL" if c[-1] else "", flush=True)
print("F11 certificates (sqfree degree, V, Euler signs, deficit):",dict(fcert))
```
