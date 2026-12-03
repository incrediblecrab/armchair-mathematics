```python
from itertools import combinations
from functools import lru_cache
from math import comb
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

N, Q = 511, 15
rank = np.array([x.bit_count() for x in range(512)])
masks = np.arange(512, dtype=int)
le = (masks[:,None] & masks[None,:]) == masks[:,None]
lt = le & (masks[:,None] != masks[None,:])
ltcsr = csr_matrix(lt)
inc = ~(le | le.T)
layers = [sorted((x for x in range(512) if x.bit_count()==k)) for k in range(10)]

# Minimum upper shadow at the next rank, by Kruskal-Katona applied to
# complements. Compute its integer table by taking initial colex segments.
up = {}
for k in range(4):
    pass
for k in range(5):
    seen = set()
    tab = [0]
    for c in layers[9-k]:  # integer order is colex
        for i in range(9):
            if c & (1<<i):
                seen.add(c ^ (1<<i))
        tab.append(len(seen))
    up[k] = tab
    assert tab[-1] == comb(9,k+1)

# lowpre[b] = lower bound on the number of rank-4 masks above a
# b-member antichain of ranks <=3. Members of each newly added rank
# are disjoint from the previous upper shadow.
dp = {0:0}
for k in range(4):
    nd = {}
    for size,occupied in dp.items():
        for add in range(comb(9,k)-occupied+1):
            z = up[k][occupied+add]
            nd[size+add] = min(nd.get(size+add,1000),z)
    dp = nd
low = [(b+j,j,v+j) for b,v in dp.items() for j in range(127-v) if b+j]
cnt,mid,closure = np.asarray(low,dtype=int).T
up4 = np.asarray(up[4],dtype=int)
# Both the low part and the complements of the high part are nonempty
# when S is exceptional. A 5-set above the low closure cannot be in
# the complemented high closure (after turning it back into a 5-set).
# t <= number of unrepresented pairs <= 126-max(m4,m5).
best = np.full(127,-10000,dtype=int)
for l,j,v in low:
    ok = (closure + up4[v] <= 126) & (v + up4[closure] <= 126) & (l+cnt<=126)
    sizes = l+cnt[ok]
    values = 6*sizes+126-np.maximum(j,mid[ok])
    np.maximum.at(best,sizes,values)
best = np.maximum.accumulate(best)
print("rank-profile upper bound on 6|B|+t for width caps 110..126:",
      best[110:].tolist(),flush=True)

# If m four-sets are unshattered, bound every lower-rank deficit using
# its iterated minimum upper shadow. S itself and its subsets are shattered.
w = [252,224,189,144,84]
loss = []
for m in range(127):
    deficits = []
    for i in range(4):
        possible = []
        for u in range(comb(9,i)-comb(4,i)+1):
            z = u
            for k in range(i,4):
                z = up[k][z]
            if z<=m:
                possible.append(u)
        deficits.append(max(possible))
    loss.append(sum(c*z for c,z in zip(w,deficits))+84*m)
assert loss[0]==0

def subs(m):
    s = m
    while True:
        yield s
        if not s: break
        s = (s-1)&m

def width(ids):
    # The upper-bound certificate is a partition of the domain into
    # chains. Validate it mask-by-mask, not just by solver status.
    edges = ltcsr[ids][:,ids]
    succ = maximum_bipartite_matching(edges,perm_type="column")
    haspred = set(int(j) for j in succ if j>=0)
    assert len(haspred)==np.count_nonzero(succ>=0)
    heads = set(range(len(ids)))-haspred
    covered = set()
    for i in heads:
        while i>=0:
            assert i not in covered
            covered.add(i)
            j = int(succ[i])
            if j>=0:
                assert lt[ids[i],ids[j]]
            i = j
    assert len(covered)==len(ids)
    return len(heads)

for a in range(3):
    R = (1<<a)-1
    for i in range(a+1):
        for j in range(5-a):
            k = 4-i-j
            if not 1<=k<=5: continue
            S = ((1<<i)-1) | (((1<<j)-1)<<a) | (((1<<k)-1)<<4)
            T = N^S
            root_ok = ((masks & Q)!=R) & (masks!=S) & (masks!=T)
            # Shattering exceptional S requires A strictly above S and
            # B strictly below T. Canonicalize witness pairs only, not
            # families: every other member remains an unrestricted mask.
            cells = [c&T for c in (R,Q^R,N^Q)]
            seen = set()
            widths = Counter()
            labeled = 0
            for p in subs(T):
                A = S|p
                if not root_ok[A]: continue
                for B in subs(T):
                    if not root_ok[B] or not inc[A,B]: continue
                    labeled += 1
                    key = tuple(((p&B&c).bit_count(),(p&~B&c).bit_count(),
                                 (B&~p&c).bit_count()) for c in cells)
                    if key in seen: continue
                    seen.add(key)
                    allowed = root_ok & inc[A] & inc[B]
                    ids = np.flatnonzero(allowed)
                    # Witnesses are incomparable to every remaining mask.
                    widths[2+width(ids)] += 1
            if not widths:
                print("no possible witness pair:",(a,i,j),flush=True)
                continue
            W = max(widths)
            Z = int(best[W])
            K = 31752-42*Z   # 252*126 - 42*upper(6|B|+t)
            mmin = next((m for m in range(127) if loss[m]>K),None)
            print("root",(a,i,j),"labeled pairs,orbits",labeled,len(seen),
                  "width cap",W,"6|B|+t cap",Z,
                  "failure needs missing weight >",K,
                  "and at least this many unshattered four-sets:",mmin,flush=True)
```
