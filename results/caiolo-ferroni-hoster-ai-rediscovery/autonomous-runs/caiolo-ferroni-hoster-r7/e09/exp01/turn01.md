```python
from itertools import permutations, combinations_with_replacement
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

# Bit 7*(u-1)+(v-1) denotes the retained pair (u,v).
pairs = [(u, v) for u in range(1, 4) for v in range(1, 8)]
vec = [(v if u & 1 else 0) | ((v << 3) if u & 2 else 0) for u, v in pairs]
N = 1 << 21
full = N - 1

def rank(mask):
    piv = {}
    while mask:
        b = mask & -mask
        mask ^= b
        z = vec[b.bit_length()-1]
        while z and z.bit_length() in piv:
            z ^= piv[z.bit_length()]
        if z:
            piv[z.bit_length()] = z
    return len(piv)

# Intersections of binary linear hyperplanes give exactly all ambient flats.
closed = {full}
for h in range(1, 64):
    m = sum(1 << i for i,z in enumerate(vec) if (z & h).bit_count() % 2 == 0)
    closed |= {f & m for f in closed}
levels = [[] for _ in range(7)]
rk = np.full(N, 7, dtype=np.uint8)
for f in sorted(closed):
    k = rank(f)
    levels[k].append(f)
    rk[f] = k
# The rank of any subset is the minimum rank of a containing flat.
for i in range(21):
    a = rk.reshape(-1, 2, 1 << i)
    np.minimum(a[:,0], a[:,1], out=a[:,0])
assert rk.max() == 6 and list(map(len, (levels[0], levels[6]))) == [1,1]
print("ambient flat counts", list(map(len, levels)), flush=True)

# First quotient by row permutations; then apply all 168 column maps.
col = []
for a,b,c in permutations(range(1,8), 3):
    if c == a ^ b:
        continue
    g = [(a if v&1 else 0) ^ (b if v&2 else 0) ^ (c if v&4 else 0)
         for v in range(1,8)]
    p = [0]*128
    for m in range(1,128):
        bit = m & -m
        p[m] = p[m ^ bit] | (1 << (g[bit.bit_length()-1]-1))
    col.append(p)
assert len(col) == 168
seen = bytearray(N)
reps, weights = [], []
for a,b,c in combinations_with_replacement(range(128),3):
    x = a | b<<7 | c<<14
    if seen[x]:
        continue
    orbit = set()
    for p in col:
        i,j,k = sorted((p[a], p[b], p[c]))
        orbit.add(i | j<<7 | k<<14)
    for y in orbit:
        seen[y] = 1
    reps.append(x)
    weights.append(len(orbit) * (1 if a==c else 3 if a==b or b==c else 6))
assert sum(weights) == N
print("restriction orbit counts by rank", sorted(Counter(int(rk[x]) for x in reps).items()),
      "total labelled", sum(weights), flush=True)

L = [np.array(s, dtype=np.int32) for s in levels]
inc = {(k,j): csr_matrix(((L[k][:,None] & L[j]) == L[j]).astype(np.int64))
       for k in range(2,6) for j in range(1,k)}

def gamma_transform(r):
    d = r-1
    A = np.zeros((1<<d, d//2+1), dtype=np.int64)
    for s in range(1<<(d-1)):
        if s & (s<<1):
            continue
        t = ((1<<d)-1)^s
        j = t
        while True:
            A[j,s.bit_count()] += (-1)**((t^j).bit_count())
            if j == 0:
                break
            j = (j-1)&t
    return A

T = {r:gamma_transform(r) for r in (5,6)}
t = sp.Symbol("t")

@lru_cache(None)
def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    assert not p.is_zero
    z = 0
    while p.TC() == 0:
        p = p.exquo(sp.Poly(t,t,domain=sp.QQ))
        z += 1
    q = p.sqf_part()
    seq = q.sturm()
    def variations(s):
        s = [i for i in s if i]
        return sum(a!=b for a,b in zip(s,s[1:]))
    v = tuple(variations(vals) for vals in (
        [sp.sign(s.LC())*(-1)**s.degree() for s in seq],
        [sp.sign(s.TC()) for s in seq],
        [sp.sign(s.LC()) for s in seq]))
    return z, q.degree(), v

stats = {r:Counter() for r in T}
labelled = Counter()
worst = {}
probe_range = {}
hits = []
ids = [i for i,x in enumerate(reps) if rk[x] >= 5]
for start in range(0,len(ids),48):
    ix = ids[start:start+48]
    X = np.array([reps[i] for i in ix], dtype=np.int32)
    B = len(X)
    flags = np.ones((B,32),dtype=np.int64)
    end = {}
    for k in range(1,6):
        w = 1<<(k-1)
        E = np.empty((len(L[k]),B,w),dtype=np.int64)
        E[:,:,0] = 1
        for j in range(1,k):
            h = 1<<(j-1)
            E[:,:,h:2*h] = (inc[k,j] @ end[j].reshape(len(L[j]),-1)).reshape(len(L[k]),B,h)
        E *= (rk[L[k][:,None] & X] == k)[:,:,None]
        end[k] = E
        flags[:,w:2*w] = E.sum(axis=0)
    for r,A in T.items():
        gammas = flags[:,:len(A)] @ A
        for j,i in enumerate(ix):
            x = reps[i]
            if rk[x] < r:
                continue
            g = tuple(map(int,gammas[j]))
            z,n,v = sturm(g)
            stats[r][(z,n,v)] += 1
            labelled[r] += weights[i]
            if v[0]-v[1] != n:
                hits.append((x,r,g,z,n,v))
            a,b,c = g
            if a*c>0:
                score = Fraction(b*b,4*a*c)
                if r not in worst or score < worst[r][0]:
                    worst[r] = score,x,g
            if x == full:
                print("full 2x3", r, "gamma", g, "Sturm", v)
for r in T:
    print("rank",r,"orbit tests",sum(stats[r].values()),"labelled tests",labelled[r],
          "(zero multiplicity, square-free degree, variations):",dict(stats[r]))
    if r in worst:
        score,x,g = worst[r]
        print("minimum b^2/(4ac)",score,"retained pairs",
              [p for i,p in enumerate(pairs) if x>>i&1],"gamma",g)
print("hit count",len(hits),"first hits",hits[:8],flush=True)
```
