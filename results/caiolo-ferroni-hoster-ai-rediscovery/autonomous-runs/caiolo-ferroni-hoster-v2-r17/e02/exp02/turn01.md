```python
from itertools import permutations, combinations_with_replacement
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

# Bit v-1 in each of (A,B,C) selects (v,0), (0,v), (v,v), respectively.
cols = [k*v for k in (1, 8, 9) for v in range(1, 8)]
def pack(a, b, c):
    return a | (b << 7) | (c << 14)

gl = []
for p, q, r in permutations(range(1, 8), 3):
    if r == p ^ q:
        continue
    img = [0, p, q, p^q, r, r^p, r^q, p^q^r]
    tab = [0]*128
    for m in range(1, 128):
        v = (m & -m).bit_length()
        tab[m] = tab[m & (m-1)] | (1 << (img[v]-1))
    gl.append(tab)
assert len(gl) == 168

seen = bytearray(1 << 21)
reps, weights = [], []
for a, b, c in combinations_with_replacement(range(128), 3):
    m = pack(a, b, c)
    if seen[m]:
        continue
    orbit = {pack(*sorted((g[a], g[b], g[c]))) for g in gl}
    for k in orbit:
        seen[k] = 1
    reps.append(m)
    weights.append(len(orbit) * (1 if a == c else 3 if a == b or b == c else 6))
assert len(reps) == 3178 and sum(weights) == 2**21

# The kernel of (u,v,w) -> (u+w,v+w) has dimension dim(A intersect B intersect C),
# where A,B,C here denote the spans of the three selected vector sets in F_2^3.
dim = np.empty(128, dtype=np.int8)
cl = np.empty(128, dtype=np.int32)
for m in range(128):
    s = {0}
    for v in range(1, 8):
        if m & (1 << (v-1)):
            s |= {u^v for u in s}
    dim[m] = len(s).bit_length()-1
    cl[m] = sum(1 << (v-1) for v in s if v)
rank = (dim[:, None, None] + dim[None, :, None] + dim[None, None, :]
        - dim[cl[:, None, None] & cl[None, :, None] & cl[None, None, :]]).ravel()
reps, weights = np.array(reps, dtype=np.int32), np.array(weights, dtype=np.int64)
keep = rank[reps] == 6
print("all orbits, spanning orbits, labeled spanning masks:",
      len(reps), int(keep.sum()), int(weights[keep].sum()), flush=True)
reps, weights = reps[keep], weights[keep]

levels = [[1]]  # Each integer encodes a subspace by its 64 vector-membership bits.
for d in range(6):
    nxt = set()
    for W in levels[-1]:
        elements = [k for k in range(64) if W >> k & 1]
        todo = ((1 << 64)-1) ^ W
        while todo:
            v = (todo & -todo).bit_length()-1
            coset = sum(1 << (v^w) for w in elements)
            nxt.add(W | coset)
            todo &= ~coset
    levels.append(sorted(nxt))
assert list(map(len, levels)) == [1, 63, 651, 1395, 651, 63, 1]
ambient, pointmask = [], []
span_check = 0
for d, level in enumerate(levels):
    masks = [sum(1 << j for j, v in enumerate(cols) if W >> v & 1) for W in level]
    codim = 6-d
    span_check += (-1)**codim * 2**(codim*(codim-1)//2) * sum(2**m.bit_count() for m in masks)
    possible = [j for j, m in enumerate(masks) if rank[m] == d]
    ambient.append(np.array([level[j] for j in possible], dtype=np.uint64))
    pointmask.append(np.array([masks[j] for j in possible], dtype=np.int32))
assert span_check == int(weights.sum())
inc = {(i,j): csr_matrix((ambient[i][:, None] & ambient[j]) == ambient[i][:, None],
                         dtype=np.int64)
       for i in range(6) for j in range(i+1, 7)}

# U = (H*)^sgn. Removing the twist in Definitions 2.4 and 3.1 gives
# (x delta - chi^rev) U = (x-1) delta. Left multiplication by zeta^rev
# gives K U = zeta^rev, with K_ij = 1+x+...+x^(rank difference).
records = []
for start in range(0, len(reps), 64):
    batch = reps[start:start+64]
    n = len(batch)
    U = {6: np.zeros((1,n,3), dtype=np.int64)}
    U[6][:,:,0] = 1
    for i in reversed(range(6)):
        h = np.zeros((len(ambient[i]), n, 3), dtype=np.int64)
        if 6-i <= 2:
            h[:,:,6-i] = 1
        for j in range(i+1,7):
            v = (inc[i,j] @ U[j].reshape(len(ambient[j]), n*3)).reshape(h.shape)
            h -= v
            h[:,:,1:] -= v[:,:,:2]
            if j-i >= 2:
                h[:,:,2] -= v[:,:,0]
        h *= (rank[pointmask[i][:,None] & batch] == i)[:,:,None]
        U[i] = h
    for m, (h0,h1,h2) in zip(batch.tolist(), U[0][0].tolist()):
        a, b = h0, h1-5*h0
        c = h2-10*a-3*b
        assert min(a,b,c) > 0
        records.append((m, (a,b,c), Fraction(4*a*c, b*b), b*b-4*a*c))

def masks(m):
    return (m & 127, (m >> 7) & 127, m >> 14)

best = max(z[2] for z in records)
winners = [z for z in records if z[2] == best]
hits = [z for z in records if z[3] < 0]
print("discriminant signs (-,0,+):",
      [sum((int(z[3]>0)-int(z[3]<0)) == s for z in records) for s in (-1,0,1)])
print("maximum 4ac/b^2:", best, "number of maximizing orbits:", len(winners))
print("first maximizer (masks, gamma, D):", masks(winners[0][0]), winners[0][1], winners[0][3])
for n in sorted({z[0].bit_count() for z in records}):
    row = [z for z in records if z[0].bit_count() == n]
    print("size, spanning orbits, maximum ratio:", n, len(row), max(z[2] for z in row))

def verify(z):
    m, gamma, ratio, disc = z
    # Independent flat enumeration by intersection with all ambient hyperplanes.
    flats = {m}
    for p in range(1,64):
        hyp = sum(1 << j for j,v in enumerate(cols) if (p & v).bit_count()%2 == 0)
        flats |= {f & hyp for f in flats}
    def binary_rank(f):
        basis = [0]*6
        for j,v in enumerate(cols):
            if not (f >> j & 1):
                continue
            while v:
                k = v.bit_length()-1
                if not basis[k]:
                    basis[k] = v
                    break
                v ^= basis[k]
        return sum(bool(b) for b in basis)
    fs = sorted(flats, key=lambda f:(binary_rank(f), f))
    ranks = [binary_rank(f) for f in fs]
    groups = [[i for i,r in enumerate(ranks) if r == j] for j in range(7)]
    dp, flag = {0:[1]}, [1]
    for J in range(1,32):
        j = J.bit_length()
        I = J ^ (1 << (j-1))
        dp[J] = [sum(v for k,v in zip(groups[I.bit_length()], dp[I]) if fs[k] & ~fs[g] == 0)
                 for g in groups[j]]
        flag.append(sum(dp[J]))
    beta = flag.copy()
    for i in range(5):
        for J in range(32):
            if J >> i & 1:
                beta[J] -= beta[J ^ (1 << i)]
    stable = [s for s in range(16) if not (s & (s << 1))]
    gamma2 = tuple(sum(beta[31^s] for s in stable if s.bit_count()==k) for k in range(3))
    assert gamma == gamma2

    # Direct full-polynomial inversion from Definitions 2.4, 2.8 and 3.1.
    N = len(fs)
    above = [[j for j in range(i+1,N) if fs[i] & ~fs[j] == 0] for i in range(N)]
    H = [None]*N
    H[-1] = [1]
    for i in reversed(range(N-1)):
        mu = {i:1}
        raw = {j:[0]*(ranks[j]-ranks[i]+1) for j in above[i]}
        for k in [i]+above[i]:
            d, u = ranks[k]-ranks[i], mu[k]
            if k != i:
                raw[k][d] += u
            for j in above[k]:
                mu[j] = mu.get(j,0)-u
                raw[j][d] += u
        out = [0]*(6-ranks[i])
        for j,P in raw.items():
            d = ranks[j]-ranks[i]
            assert sum(P)==0
            q = 0
            for k in range(d):
                q -= P[k]
                for h,v in enumerate(H[j]):
                    out[k+h] += (-1)**d * q*v
        H[i] = out
    x = sp.symbols("x")
    a,b,c = gamma
    P = sp.Poly(a*(1+x)**5+b*x*(1+x)**3+c*x*x*(1+x),x)
    assert H[0] == list(reversed(P.all_coeffs()))
    Q = P.sqf_part()
    st = Q.sturm()
    def variations(signs):
        v = [int(sp.sign(s)) for s in signs if s != 0]
        return sum(i!=j for i,j in zip(v,v[1:]))
    variations3 = (variations([s.LC()*(-1)**s.degree() for s in st]),
                   variations([s.eval(0) for s in st]), variations([s.LC() for s in st]))
    print("verified masks:", masks(m), "flats by rank:", list(map(len,groups)))
    print("beta([5]\\S), indexed by S bitmask:", [(s,beta[31^s]) for s in stable])
    print("gamma:", gamma, "H* ascending:", H[0], "D:", disc, "ratio:", ratio)
    print("square-free degree, Sturm variations at -infinity,0,+infinity:",
          Q.degree(), variations3)

verify(winners[0])
if hits and hits[0][0] != winners[0][0]:
    verify(hits[0])
```
