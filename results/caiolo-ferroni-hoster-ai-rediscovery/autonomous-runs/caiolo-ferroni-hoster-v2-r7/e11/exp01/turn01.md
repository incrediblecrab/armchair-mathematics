```python
import itertools
from math import comb
import numpy as np

def mask(it):
    return sum(1 << i for i in it)

lines = sorted(mask(T) for T in itertools.combinations(range(9), 3)
               if sum(p % 3 for p in T) % 3 == sum(p // 3 for p in T) % 3 == 0)
L = 7
other = [s for s in lines if s != L]
assert len(other) == 11 and L in lines

def bit_images(images):
    a = np.zeros(1 << len(images), dtype=np.int32)
    for i, j in enumerate(images):
        a[1 << i:2 << i] = a[:1 << i] | (1 << j)
    return a

# Quotient the 20 non-repeated column positions by the stabilizer of L.
canon = np.arange(1 << 20, dtype=np.int32).reshape(-1, 512)
for a, d, b, u in itertools.product((1, 2), (1, 2), range(3), range(3)):
    perm = [((a*(p % 3) + b*(p // 3) + u) % 3) + 3*((d*(p // 3)) % 3)
            for p in range(9)]
    pi = bit_images(perm)
    li = bit_images([other.index(int(pi[s])) for s in other])
    np.minimum(canon, (li[:, None] << 9) | pi, out=canon)
reps, orb = np.unique(canon.ravel(), return_inverse=True)
orb = orb.astype(np.int32).ravel()
N = len(reps)

# v[S,U] = maximum matching from the selected line columns to available rows U.
U = np.arange(512)
pc = np.array([s.bit_count() for s in range(512)], dtype=np.int8)
def add_column(old, support):
    new = old.copy()
    for i in range(9):
        b = 1 << i
        if b & support:
            np.maximum(new, old[:, U & ~b] + ((U & b) != 0), out=new)
    return new

v = np.zeros((1, 512), dtype=np.int8)
for s in other:
    v = np.concatenate((v, add_column(v, s)))
ranks = []
for c in range(4):
    # A maximum matching can always reserve the selected identity rows.
    ranks.append((v[:, 511 ^ U] + pc).ravel())
    if c < 3:
        v = add_column(v, L)
ranks.extend([ranks[3], ranks[3]])
rk = np.stack([r[reps] for r in ranks])
ordinary_closed = np.ones_like(rk, dtype=bool)
for c, r in enumerate(ranks):
    for i in range(20):
        bit = 1 << i
        ordinary_closed[c] &= ((reps & bit) != 0) | (r[reps | bit] > rk[c])

def submask_lists(n):
    out = [np.array([0], dtype=np.int32)]
    for s in range(1, 1 << n):
        b = s & -s
        t = out[s ^ b]
        out.append(np.concatenate((t, t | b)))
    return out

subs9, subs11 = submask_lists(9), submask_lists(11)
orbit_sizes = np.bincount(orb)
def flat_inversion(m):
    flat = ordinary_closed[:m+1].copy()
    for c in range(m):
        flat[c] &= rk[c+1] > rk[c]
    counts = [sum(comb(m,c)*int(orbit_sizes[flat[c] & (rk[c] == k)].sum())
                  for c in range(m+1)) for k in range(10)]
    assert counts[0] == counts[9] == 1
    # F=A^{-1}, H*=FB. Acc[k,c,i] is the contribution of one source
    # flat of type (c,i) to a containing target of rank k. For k=9
    # use B_e-A_e rather than -A_e to obtain H* directly.
    acc = np.zeros((10, m+1, N, 5), dtype=np.int64)
    for k in range(10):
        bound = int(np.abs(acc[k]).max()) * (1 << (20+m))
        dtype = object if bound >= (1 << 62) else np.int64
        for c in range(m+1):
            ids = np.flatnonzero(flat[c] & (rk[c] == k))
            if not len(ids):
                continue
            values = np.zeros((len(ids), 5), dtype=np.int64)
            if k == 0:
                values[0, 0] = 1
            else:
                for j, i in enumerate(ids):
                    S = int(reps[i])
                    ix = orb[((subs11[S >> 9][:, None] << 9) |
                               subs9[S & 511]).ravel()]
                    val = sum(comb(c, z)*acc[k,z,ix].sum(axis=0, dtype=dtype)
                              for z in range(c+1))
                    assert all(0 <= int(x) < (1 << 58) for x in val)
                    values[j] = val
            if k == 9:
                h = list(map(int, values[0]))
                g = []
                for i in range(5):
                    g.append(h[i] - sum(g[j]*comb(8-2*j,i-j) for j in range(i)))
                print("m", m, "rank_counts", counts, "G_ascending", g, flush=True)
                return g
            for dest in range(k+1, 10):
                e = dest-k
                length = e if dest == 9 else e+1
                w = values.cumsum(axis=1)
                if length < 5:
                    w[:,length:] -= values.cumsum(axis=1)[:,:-length]
                acc[dest,c,ids] = w if e % 2 else -w

def signed(g):
    def val(p,q):
        return sum(a*p**i*q**(4-i) for i,a in enumerate(g))
    return [g[4], -val(-3,1), val(-1,4), -val(-1,22), g[0]]

gs = [flat_inversion(m) for m in range(1,6)]
def differences(a,b,c):
    return [list(a), [y-x for x,y in zip(a,b)],
            [z-2*y+x for x,y,z in zip(a,b,c)]]

print("signed rows at m=1,2:", [signed(g) for g in gs[:2]])
print("G coefficient vectors in 1, (m-3), binom(m-3,2):", differences(*gs[2:]))
cert = differences(*(signed(g) for g in gs[2:]))
print("signed certificate rows in same basis:", cert)
print("strict for every integer m>=3 by nonnegative differences:",
      min(cert[0]) > 0 and min(cert[1]+cert[2]) >= 0)
```

