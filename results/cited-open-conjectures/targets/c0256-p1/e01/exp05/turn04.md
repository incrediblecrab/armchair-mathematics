```python
from itertools import combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# O is an arbitrary odd mask periodic modulo q, not a union of whole
# valuation layers. The even mask can have unlimited further dyadic depth.
# In the odd-density window a counterexample needs even e,2e both selected:
# otherwise the layer inequalities in the proof of Prop. 2 give <=5/8.
# By odd dilation normalize e=2*s, s a power of two. O avoids every
# length-three progression of step e, including those wrapping around.
@lru_cache(None)
def cycle_masks(L,w):
    if not 0 <= w <= 2*L//3:
        return ()
    holes = L-w
    deficit = 2*holes-w
    masks = set()
    for misses in combinations_with_replacement(range(holes), deficit):
        g = [2]*holes
        for i in misses:
            g[i] -= 1
        if min(g)<0:
            continue
        a = pos = 0
        for run in g:
            a |= ((1<<run)-1) << (pos+1)
            pos += 1+run
        assert pos==L
        for _ in range(L):
            masks.add(a)
            a = (a>>1) | ((a&1)<<(L-1))
    return sorted(masks)

def odd_masks(M,m,s):
    L = M//s
    mx = 2*L//3
    def rec(j,left,mask):
        if j==s:
            if left==0:
                yield mask
            return
        for w in range(max(0,left-(s-j-1)*mx), min(mx,left)+1):
            for a in cycle_masks(L,w):
                b = sum(1<<(j+s*i) for i in range(L) if a>>i&1)
                yield from rec(j+1,left-w,mask|b)
    yield from rec(0,m,0)

def run(M,m,s):
    q = 2*M
    threshold = 5*q//4-2*m
    ix = np.arange(q)
    I,J = ix[:,None],ix[None,:]
    stats = Counter()
    upper_hist = Counter()
    worst = None
    peak = -1
    for mask in odd_masks(M,m,s):
        O = np.zeros(q,dtype=bool)
        O[1::2] = [(mask>>i)&1 for i in range(M)]
        assert O.sum()==m and not np.any(O & np.roll(O,-2*s) & np.roll(O,-4*s))
        def three(a,b,c):
            # Inverse Smith equations for even pair sums 2a,2b,2c.
            # Each selected even representative can be chosen independently;
            # its half is fixed mod q by its class modulo 2q.
            return (O[(a+b-c)%q] & O[(a+c-b)%q] &
                    O[(b+c-a)%q] & O[(a+b+c)%q])
        # An edge forbids two fibers from both being nonempty. Repeated
        # pair sums are intentional: these include degenerate generators.
        G = three(I,I,J)
        G = G | G.T | three(I,J,s) | three(I,J,2*s)
        dead = G.diagonal().copy() | G[s] | G[2*s]
        dead[0] |= False  # the fiber of zero need not itself be empty
        stats['masks'] += 1
        if dead[s] or dead[2*s]:
            stats['fixed e,2e already impossible'] += 1
            continue

        # Additional edges mean only d_i+d_j<=1 for fiber densities.
        # For t in A, A intersect (A-t) is sum-free. Its odd part is
        # completely known, so a present even pair y,y+t is forbidden
        # whenever y lies in D+D or D-D, D=O intersect (O-t).
        for p in (s,2*s):
            D = np.flatnonzero(O & np.roll(O,-2*p))
            forbidden = np.zeros(q,dtype=bool)
            forbidden[(D[:,None]+D)%q] = True
            forbidden[(D[:,None]-D)%q] = True
            u = ix[forbidden[(2*ix)%q]]
            v = (u+p)%q
            G[u,v] = G[v,u] = True
        live = np.flatnonzero(~dead)
        H = csr_matrix(G[np.ix_(live,live)])
        matching = maximum_bipartite_matching(H,perm_type='column')
        # Sum the matched inequalities in the bipartite double cover;
        # each live density has two copies, each individually <=1.
        twice_upper = 2*len(live)-np.count_nonzero(matching>=0)
        upper_hist[int(twice_upper)] += 1
        if twice_upper>2*threshold:
            stats['matching inconclusive'] += 1
        else:
            stats['matching excludes strict excess'] += 1
        if twice_upper>peak:
            peak=int(twice_upper)
            worst=hex(mask)
    print('odd period, odd count, normalized e:',q,m,2*s,
          'stats:',dict(stats),'required even density sum >',threshold,
          'histogram of twice upper bounds:',sorted(upper_hist.items()),
          'worst odd mask (bit i = residue 2i+1):',worst,flush=True)

# These are all feasible e valuations for the indicated odd counts.
# 21/32 and 42/64 are the top dyadic densities below 2/3.
for M,m in ((32,21),(64,42)):
    for s in (1,2,4,8,16,32):
        if s<=M and s*(2*(M//s)//3)>=m:
            run(M,m,s)
```
