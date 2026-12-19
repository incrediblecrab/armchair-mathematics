```python
import time
from collections import Counter
from itertools import combinations
from math import factorial

import networkx as nx
import numpy as np

start = time.monotonic()
G = nx.from_graph6_bytes(br"KvZU\]t}a^Nf")
B = nx.to_numpy_array(G, dtype=np.int64)
h = len(B)
H = 1 - B
K4 = sorted({tuple(sorted(c)) for c in nx.find_cliques(G) if len(c) == 4})
assert max(map(len, nx.find_cliques(G))) == 4
p2 = 2 ** np.arange(h, dtype=np.int32)
p3 = 3 ** np.arange(h, dtype=np.int32)
bits = ((np.arange(2**h)[:, None] & p2) != 0).astype(np.int64)
enc = (bits @ p3).astype(np.int32)

# w in a fixed mass order is a nonnegative combination of its prefix
# indicators. Seek one quadratic upper bound passing every nested pair.
# Direct: 16*s+(C)-9*(sum w)^2 <= w'Tw with
# T_ij=16*(B_ij+Y_ij)^2-9, Y PSD.
# Complement: s+(C) <= 3*w'Bw/4 + s-(sqrt(W) H sqrt(W))
# by rank-one interlacing and spectral Turan. Use a PSD lower
# approximant to H to obtain another quadratic upper bound.
pool = []
keys = set()
def add(T, name):
    assert T.dtype == np.int64 and np.max(np.abs(T))*int(h*h) < 2**60
    k = T.tobytes()
    if k not in keys:
        keys.add(k)
        pool.append((T, name))

add(16*B-9, "trace")
def direct(Y, d, name):
    add(16*(d*B+Y)**2-9*d*d, name)
def complement(Y, d, name):
    add((12*B-9)*d*d + 16*(d*H-Y)**2, name)

for K in K4:
    N = B[:, K]
    direct(N @ (4*np.eye(4, dtype=np.int64)-1) @ N.T, 4, "clique direct")
    N = H[:, K]
    complement(N @ N.T, 1, "clique complement")

def spectral(S, sign, name):
    A = B if sign == -1 else H
    a, U = np.linalg.eigh(A[np.ix_(S,S)].astype(float))
    m = sign*a > .09
    F = (A[:, S] @ U[:, m]) / np.sqrt(sign*a[m])
    R = np.rint(64*F).astype(np.int64)
    (direct if sign == -1 else complement)(R@R.T, 64**2, name)

for sign in (-1, 1):
    spectral(list(range(h)), sign, "whole")
    for j in range(h):
        spectral([i for i in range(h) if i != j], sign, "one deleted")
    for K in K4:
        S = [i for i in range(h) if i in K or sum(B[i, list(K)]) == 3]
        if len(S)>4:
            spectral(S, sign, "clique neighborhood")

rng = np.random.default_rng(591848)
for _ in range(100):
    S = sorted(rng.choice(h, rng.integers(5,h), replace=False))
    for sign in (-1,1):
        spectral(S, sign, "sampled support")

# A comparable pair P subset R is coded by enc[P]+enc[R] in ternary.
# good[code] is a bitset of rational certificates passing that mixed pair.
codes = np.arange(3**h, dtype=np.int32)
lhs = np.zeros_like(codes)
rhs = np.zeros_like(codes)
for i in range(h):
    digit = (codes//p3[i]) % 3
    lhs += (digit==2)*p2[i]
    rhs += (digit!=0)*p2[i]
assert np.array_equal(enc[lhs]+enc[rhs], codes)
words = (len(pool)+63)//64
good = np.zeros((3**h,words),dtype=np.uint64)
for j,(T,name) in enumerate(pool):
    rows = bits @ T
    q = np.zeros(len(codes),dtype=np.int64)
    for i in range(h):
        q += rows[lhs,i] * ((rhs & p2[i]) != 0)
    good[:,j//64] |= (q<=0).astype(np.uint64) << np.uint64(j%64)
del lhs, rhs, codes
# mix[P,R] passes iff P's mixed term passes with every superset of R.
mix = good.copy()
for i in range(h):
    a = mix.reshape(-1,3,3**i,words)
    a[:,0] &= a[:,1]
tail = mix[2*enc].copy()
for i in range(h):
    a = tail.reshape(-1,2,2**i,words)
    a[:,0] &= a[:,1]
print("core",repr(nx.to_graph6_bytes(G,header=False).strip()),"K4s",len(K4),
      "pool",dict(Counter(n for _,n in pool)),"prep seconds",round(time.monotonic()-start,1),
      flush=True)

# Exact cover/prune, batching independent partial permutations.
# 'miss' counts order cones that no member of THIS pool certifies.
# Both passes and misses prune all orderings of the remaining vertices.
stats = Counter()
misses = []
identity = np.bitwise_or.reduce(good[0:1],axis=0)
def visit(pr, S, live, depth):
    for off in range(0,len(S),2500):
        P = pr[off:off+2500]
        M = S[off:off+2500]
        L = live[off:off+2500]
        if depth:
            ids = P + enc[M,None]
            L = L & np.bitwise_and.reduce(good[ids],axis=1)
            possible = L.any(axis=1)
            done = (L & tail[M] & np.bitwise_and.reduce(mix[ids],axis=1)).any(axis=1)
        else:
            possible = np.ones(len(M),dtype=bool)
            done = tail[M].any(axis=1)
        mult = factorial(h-depth)
        stats["pass"] += int(done.sum())*mult
        stats["miss"] += int((~possible).sum())*mult
        stats["nodes"] += len(M)
        if (~possible).any() and len(misses)<6:
            for a in P[~possible][:6-len(misses)]:
                diffs = np.diff(np.r_[0,a])
                misses.append([int(np.flatnonzero(p3==x)[0]) for x in diffs])
        more = possible & ~done
        if not more.any():
            continue
        if time.monotonic()-start > 219:
            stats["time-skipped"] += int(more.sum())*mult
            continue
        P,M,L = P[more],M[more],L[more]
        r,i = np.where((M[:,None]&p2)==0)
        N = M[r] | p2[i]
        visit(np.column_stack((P[r],enc[N])), N, L[r], depth+1)
visit(np.empty((1,0),dtype=np.int32), np.zeros(1,dtype=np.int32),identity[None,:],0)
assert stats["pass"]+stats["miss"]+stats["time-skipped"]==factorial(h)
print("exact full-dimensional order cones", dict(stats), "out of",factorial(h),
      "first uncovered prefixes",misses,"seconds",round(time.monotonic()-start,1))
```
