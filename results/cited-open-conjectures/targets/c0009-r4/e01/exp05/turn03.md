```python
import itertools
import math
import time
from collections import Counter, defaultdict
import numpy as np

start = time.monotonic()
coords = range(5)
pairs = list(itertools.combinations(coords, 2))
lab = [0] + [31 ^ (1 << i) for i in coords] + [(1 << i) | (1 << j) for i,j in pairs]
blue = np.array([[(x ^ y).bit_count() == 4 for y in lab] for x in lab], dtype=np.int16)
cliques = []
for k in range(1, 7):
    for s in itertools.combinations(range(16), k):
        if any(blue[i,j] for i,j in itertools.combinations(s,2)):
            continue
        if not any(all(not blue[i,j] for i in s) for j in set(range(16))-set(s)):
            cliques.append(s)
C = np.array([[int(i in s) for i in range(16)] for s in cliques], dtype=np.int16)
autos = []
for perm in itertools.permutations(coords):
    f = [sum(((v >> i) & 1) << perm[i] for i in coords) for v in lab]
    for t in lab:
        autos.append([lab.index(v ^ t) for v in f])
autos = np.array(autos, np.int16)
print("maximal red label cliques:", sorted(Counter(map(len,cliques)).items()),
      "automorphisms:", len(autos), flush=True)

# If L is the longest reflective red alternating path, remove the
# rightmost red neighbor above each left endpoint, then the leftmost
# red neighbor below each right endpoint, alternating these rounds.
# A surviving red edge can be extended in reverse round order by one
# fresh outer vertex per round. Each round shrinks the active interval
# by at least one extreme, so absence of P_{L+1} implies
# blue_edges >= binom(N-L+1,2).
def lower_from_edges(n, B):
    return next(L for L in range(1,n+1) if math.comb(n-L+1,2) <= B)

unit = np.array([1 + (v in (0,3,29,30)) for v in lab], np.int16)
Bu = int(unit @ blue @ unit)//2
print("fixed 20 tokens: blue edges",Bu,"red edges",190-Bu,
      "all-orders lower bound on L",lower_from_edges(20,Bu),flush=True)

# Enumerate ALL multiplicity profiles up to Clebsch symmetries; the
# search below is an order-independent necessary test, not an order SAT.
# Move a heaviest label to 0 and sort its five blue neighbor weights.
# Star degree bounds follow since 0 and the four pairs containing
# coordinate i form a red clique. The five neighbors of 0 are also red.
dis = [(i,j) for i,e in enumerate(pairs) for j,f in enumerate(pairs[:i])
       if set(e).isdisjoint(f)]
degs = np.array([[int(i in e) for i in coords] for e in pairs], np.int16)
def pair_assignments(M, L, lo, hi):
    caps = [L-M]*5
    x = [0]*10
    buckets = defaultdict(list)
    def dfs(k, total):
        if total > hi or total + min((10-k)*M, sum(caps)//2) < lo:
            return
        if k == 10:
            buckets[total].append(tuple(x))
            return
        i,j = pairs[k]
        for v in range(min(caps[i],caps[j],M,hi-total)+1):
            x[k] = v
            caps[i] -= v
            caps[j] -= v
            dfs(k+1,total+v)
            caps[i] += v
            caps[j] += v
    dfs(0,0)
    return buckets

def canon(w):
    # Lex-max already requires the first entry to be a maximum and
    # its neighbor vector to be decreasing.
    ix = np.flatnonzero(w[autos[:,0]] == w[0])
    z = w[autos[ix]]
    z = z[np.all(z[:,1:5] >= z[:,2:6],axis=1)]
    return max(map(bytes, z.astype(np.uint8)))

def induced_obstruction(w, L):
    # For a submultiset of size m, choose(max(0,m-L+1),2)-B_sub
    # is convex in each individual label multiplicity. Therefore
    # testing just 0 or the full multiplicity in each coordinate suffices.
    s = np.flatnonzero(w)
    sub = np.arange(1 << len(s), dtype=np.int32)[:,None]
    h = (((sub >> np.arange(len(s))) & 1)*w[s]).astype(np.int32)
    n = h.sum(axis=1)
    twice_B = ((h @ blue[np.ix_(s,s)])*h).sum(axis=1)
    d = np.maximum(0,n-L)
    return bool(np.any(d*(d+1) > twice_B))

def search(n,L):
    bound = math.comb(n-L+1,2)
    seen = set()
    good = []
    raw = Counter()
    for M in range((n+15)//16,min(L,(7*L-2*n)//3)+1):
        bins = pair_assignments(M,L,n-M-L,n-M)
        Y = defaultdict(list)
        for t in itertools.combinations_with_replacement(range(M+1),5):
            if sum(t) <= L and n-M-sum(t) in bins:
                Y[n-M-sum(t)].append(t[::-1])
        for total, ys in Y.items():
            xs = np.asarray(bins[total], np.int16)
            for s0 in range(0,len(xs),8192):
                x = xs[s0:s0+8192]
                d = x @ degs
                bxx = sum(x[:,i]*x[:,j] for i,j in dis)
                for tup in ys:
                    y = np.array(tup, np.int16)
                    b = bxx + d @ y + M*int(y.sum())
                    ok = np.flatnonzero(b >= bound)
                    if len(ok) == 0:
                        continue
                    w = np.empty((len(ok),16), np.int16)
                    w[:,0], w[:,1:6], w[:,6:] = M,y,x[ok]
                    w = w[np.max(w @ C.T,axis=1) <= L]
                    for a in w:
                        key = canon(a)
                        if key in seen:
                            continue
                        seen.add(key)
                        e = int(a @ blue @ a)//2
                        raw[e] += 1
                        if not induced_obstruction(a,L):
                            good.append((key,e))
    print("N,L",n,L,"necessary B >=",bound,"alpha <=",L,
          "profile orbits by blue edges:",sorted(raw.items()),flush=True)
    print("surviving all induced edge tests:",len(good),
          "by (support size, B):", sorted(Counter((sum(v>0 for v in k),e)
                                                  for k,e in good).items()),flush=True)
    for k,e in sorted(good)[:15]:
        print(" representative:",[(v,t) for v,t in zip(lab,k) if t],
              "B",e,flush=True)
    print("elapsed", round(time.monotonic()-start,1), flush=True)

search(20,8)
search(22,9)
if time.monotonic()-start < 65:
    search(25,10)
```
