```python
from itertools import combinations, permutations
from collections import Counter
from functools import cache
from math import comb, factorial, gcd
import numpy as np

L = bytes(range(11))
def table(p):
    return bytes.maketrans(bytes(range(len(p))), bytes(p))

def mul(x, y):
    r = 0
    while y:
        if y & 1:
            r ^= x
        x = (x << 1) ^ (11 if x & 4 else 0)
        y >>= 1
    return r

def extend(f):
    return bytes([0, 1] + [2 + f(x) for x in range(9)])

inv = {x: next(y for y in range(1, 8) if mul(x, y) == 1) for x in range(1, 8)}
inv.update({0: 8, 8: 0})
gens = [extend(f) for f in (
    lambda x: x ^ 1 if x < 8 else 8,
    lambda x: mul(x, 2) if x < 8 else 8,
    inv.__getitem__,
    lambda x: mul(x, x) if x < 8 else 8)]
H = {L}
todo = [L]
while todo:
    h = todo.pop()
    for tr in map(table, gens):
        u = h.translate(tr)
        if u not in H:
            H.add(u)
            todo.append(u)
K = [bytes((pow(3, i, 11)*x+b) % 11 for x in L) for i in range(5) for b in L]
assert len(H) == 1512 and len(set(K)) == 55 and gcd(len(H), len(K)) == 1
seeds = [bytes(p) for p in [(0,1,2,3,4,5,7,6,9,8,10), (0,2,1,3,4,6,9,5,8,7,10)]]

def image(s, p):
    return tuple(sorted(p[x] for x in s))

four = set(combinations(L, 4))
def set_orbits(G):
    remaining = four.copy()
    result = []
    while remaining:
        s = min(remaining)
        U = {image(s, g) for g in G}
        result.append(U)
        remaining -= U
    return result

Us, Vs = set_orbits(H), set_orbits(K)
hist = [Counter() for _ in range(3)]
witness = None
for U in Us:
    for V in Vs:
        # Count hpk with I^(hpk)=O, for ANY (I,O) in U x V.
        scale = (len(H)//len(U)) * (len(K)//len(V))
        vals = [scale * sum(image(J, p) in V for J in U) for p in seeds]
        for c, v in zip(hist, vals + [sum(vals)]):
            c[v] += len(U)*len(V)
        if sum(vals) != 504 and witness is None:
            witness = (min(U), min(V), vals, sum(vals))
assert all(sum(c.values()) == comb(11,4)**2 for c in hist)
print("four-set count histograms (seed 1, seed 2, union):", list(map(dict, hist)))
print("first union mismatch (input, output, contributions, total):", witness, flush=True)

# Normalize the first two outputs by the unique k taking them to (0,1) or (0,2).
# The remaining nine positions are then classified modulo the left action of H.
ht = [bytes(x-2 for x in h[2:]) for h in H]
tailid, tails = {}, []
for t in permutations(range(9)):
    p = bytes(t)
    if p not in tailid:
        i = len(tails)
        tails.append(p)
        tr = table(p)
        tailid.update((h.translate(tr), i) for h in ht)
assert len(tailid) == factorial(9) and len(tails) == 240
reps, normal = [], {}
for v in [1, 2]:
    offset = len(reps)
    rest = bytes(x for x in L if x not in (0, v))
    reps.extend(bytes([0,v]) + t.translate(table(rest)) for t in tails)
    for k in K:
        key = (k.index(0), k.index(v))
        assert key not in normal
        normal[key] = (offset, table([rest.index(x) if x in rest else 255 for x in k]))
def orbit(p):
    o, tr = normal[p[0], p[1]]
    return o + tailid[p[2:].translate(tr)]
N = len(reps)
assert len(normal) == 110 and list(map(orbit, reps)) == list(range(N))
assert N*len(H)*len(K) == factorial(11)

def cycle_matrix(d):
    trs = []
    for S in combinations(L, d):
        for r in permutations(S[1:]):
            cyc = bytes((S[0],) + r)
            trs.append(bytes.maketrans(cyc, cyc[1:] + cyc[:1]))
    A = np.array([np.bincount([orbit(p.translate(t)) for t in trs], minlength=N)
                  for p in reps], dtype=np.int64)
    assert np.array_equal(A, A.T) and np.all(A.sum(axis=1) == len(trs))
    return A

A = cycle_matrix(2)
even = [i for i,p in enumerate(reps) if sum(p[a]>p[b] for a,b in combinations(L,2)) % 2 == 0]
odd = sorted(set(range(N))-set(even))
single = [i for i in even if A[:,i].max() <= 1]
pairs = np.array([(i,j) for i,j in combinations(single,2) if (A[:,i]+A[:,j]).max() <= 1],
                 dtype=int).reshape(-1,2)
seedids = sorted(map(orbit,seeds))
assert any(list(row) == seedids for row in pairs)
print("double cosets, size each, even cosets, collision-free singles, collision-free size-166320 pairs:",
      N, len(H)*len(K), len(even), len(single), len(pairs))
print("seed orbit IDs:", seedids, flush=True)

@cache
def parts(n, bound):
    if not n:
        return ((),)
    return tuple((a,)+p for a in range(min(n,bound),0,-1) for p in parts(n-a,a))

def content(p):
    return sum(j-i for i,a in enumerate(p) for j in range(a))
def inside(p,q):
    return len(p) <= len(q) and all(a<=b for a,b in zip(p,q))
def ctype(p):
    unseen = set(L)
    ls = []
    while unseen:
        x = min(unseen)
        l = 0
        while x in unseen:
            unseen.remove(x)
            x = p[x]
            l += 1
        ls.append(l)
    return tuple(sorted(ls,reverse=True))

@cache
def chi(p, typ):
    if not typ:
        return int(not p)
    B = tuple(a+len(p)-1-i for i,a in enumerate(p))
    ans = 0
    for b in B:
        c = b-typ[0]
        if c < 0 or c in B:
            continue
        C = sorted((set(B)-{b})|{c}, reverse=True)
        q = tuple(y for i,x in enumerate(C) if (y := x-len(C)+1+i) > 0)
        ans += (-1)**sum(c<x<b for x in B)*chi(q,typ[1:])
    return ans

hct, kct = (Counter(map(ctype,G)) for G in (H,K))
def fixed(p, ct):
    z, r = divmod(sum(n*chi(p,t) for t,n in ct.items()),sum(ct.values()))
    assert not r and z>=0
    return z
mult = {p:m for p in parts(11,11) if (m := fixed(p,hct)*fixed(p,kct))}
assert sum(mult.values()) == N
zero = [q for q in parts(16,16) if content(q)==0]
allow = {p for p in mult if p in [(11,), (1,)*11] or any(inside(p,q) for q in zero)}
forbid = mult.keys()-allow
print("active forbidden shapes, double-invariant multiplicities:", sorted((p,mult[p]) for p in forbid))
print("zero-content parents:", zero, flush=True)

# Build a central integer operator B separating the allowed and forbidden shapes.
# Then ker(prod_{a in distinct allowed eigenvalues}(B-aI)) is EXACTLY the
# simultaneous kernel of all forbidden character projectors on this quotient.
ev = {p:0 for p in mult}
B = np.zeros_like(A)
for d in range(2,6):
    typ = (d,)+(1,)*(11-d)
    sz = comb(11,d)*factorial(d-1)
    cd = {}
    for p in mult:
        cd[p], rem = divmod(sz*chi(p,typ), chi(p,(1,)*11))
        assert not rem
    if not any(ev[f]==ev[a] and cd[f]!=cd[a] for f in forbid for a in allow):
        continue
    scale = max(ev.values())-min(ev.values())+1
    B += scale*(A if d==2 else cycle_matrix(d))
    ev = {p:e+scale*cd[p] for p,e in ev.items()}
    print("class length, separating coefficient:",d,scale, flush=True)
    if not ({ev[p] for p in allow} & {ev[p] for p in forbid}):
        break
allowed_ev = sorted({ev[p] for p in allow})
unseparated = sorted(p for p in forbid if ev[p] in allowed_ev)
print("unseparated forbidden shapes:",unseparated, flush=True)

from scipy.sparse import csr_matrix
S = csr_matrix(B)
assert np.all(np.diff(S.indptr)>0)
data = S.data.astype(object)
def annihilate(x):
    for e in allowed_ev:
        x = np.add.reduceat(data*x[S.indices], S.indptr[:-1]) - e*x
        g = 0
        for z in x:
            g = gcd(g,z)
            if g == 1:
                break
        if g > 1:
            x //= g
    return x

# Exact integer row equations. A modular pivot only certifies independence;
# no candidate is accepted on the strength of a modular zero.
prime = 1000000007
piv = {}
def addpivot(x):
    u = np.array([z%prime for z in x],dtype=np.int64)
    while (nz := np.flatnonzero(u)).size:
        j = int(nz[0])
        if j not in piv:
            piv[j] = (u*pow(int(u[j]),-1,prime))%prime
            return
        u = (u-u[j]*piv[j])%prime

target = sum(m for p,m in mult.items() if ev[p] not in allowed_ev)
rng = np.random.Generator(np.random.PCG64(160511))
for step in range(target+8+N):
    if not len(pairs) or len(piv)==target:
        break
    if step < target+8:
        x = rng.integers(-1000,1001,size=N).astype(object)
    else:
        x = np.zeros(N,dtype=object)
        x[step-target-8] = 1
    row = annihilate(x)
    before = len(pairs)
    pairs = pairs[row[pairs[:,0]]+row[pairs[:,1]] == 0]
    addpivot(row)
    if before != len(pairs):
        print("exact equation",step+1,"pairs",before,"->",len(pairs), flush=True)
print("independent exact equations certified / annihilator rank:",len(piv),target)
print("surviving pairs:",len(pairs),"published pair survives:",any(list(r)==seedids for r in pairs))
for i,j in pairs[:5]:
    print("surviving seeds:",tuple(reps[i]),tuple(reps[j]))
```
