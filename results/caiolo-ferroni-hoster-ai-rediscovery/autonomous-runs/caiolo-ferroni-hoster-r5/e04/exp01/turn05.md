```python
# Try to cover even the unvisited generator sequences. A maximal flag
# has nonempty successive point blocks of sizes b1,...,br. Average its
# EL-label contribution over ALL orders of the points of the extension.
# If the resulting count polynomials share separators for every possible
# block profile, their sum certifies the whole four-extension search.
import math
from itertools import combinations
from functools import lru_cache
import numpy as np
from fractions import Fraction

def compositions(N, k):
    if k == 1:
        yield (N,)
    else:
        for a in range(1,N-k+2):
            for tail in compositions(N-a,k-1):
                yield (a,)+tail

@lru_cache(None)
def transform(r):
    # F(T) counts label orders where all comparisons outside T descend.
    # Möbius inversion on subsets gives the count with ascent set S.
    from collections import defaultdict
    W = defaultdict(lambda:[0]*5)
    for S in range(1<<(r-2)):
        if S & (S<<1):
            continue
        T = S
        while True:
            W[T][S.bit_count()] += (-1)**(S.bit_count()-T.bit_count())
            if not T:
                break
            T = (T-1)&S
    out = []
    for T,v in W.items():
        cuts = [0]+[j+1 for j in range(r-2) if T>>j&1]+[r]
        out.append((tuple(zip(cuts,cuts[1:])),tuple(v)))
    return out

@lru_cache(None)
def ordered_run(blocks):
    # The least label of the last block must be least in the whole run.
    # Fix the induced order on the previous blocks. Interleave the new
    # block (its first position is forced), and permute its elements.
    if not blocks:
        return 1
    z = blocks[-1]
    return (ordered_run(blocks[:-1]) *
            math.comb(sum(blocks)-1,z-1)*math.factorial(z))

def flag_contribution(b):
    r = len(b)
    prefix = [0]
    for v in b:
        prefix.append(prefix[-1]+v)
    H = {}
    for i in range(r):
        for j in range(i+1,r+1):
            H[i,j] = (ordered_run(b[i:j]) *
                      math.comb(prefix[j],prefix[i]))
    g = [0]*5
    for runs,w in transform(r):
        count = math.prod(H[z] for z in runs)
        for k,coef in enumerate(w):
            g[k] += coef*count
    assert min(g)>0
    return tuple(g)

def margins(g,cuts):
    return [(-1)**i*sum(a**j*b**(4-j)*v for j,v in enumerate(g))
            for i,(a,b) in enumerate(cuts)]

for s in (3,4):
    r = 6+s
    n0 = 9+s
    profiles, gs = [], []
    for n in range(n0,n0+5):
        for tail in compositions(n-1,r-1):
            b = (1,)+tail   # The seeds and nonprincipal extensions are simple.
            g = flag_contribution(b)
            scale = math.factorial(n0+4)//math.factorial(n)
            gs.append(tuple(z*scale for z in g))
            profiles.append(b)
    cuts0 = ([(-6,1),(-1,1),(-1,4),(-1,32),(0,1)] if s==3
             else [(-2,1),(-1,1),(-1,8),(-1,32),(0,1)])
    mg = [margins(g,cuts0) for g in gs]
    print("s",s,"profiles",len(gs),"negative or zero margins by cut",
          [sum(z[i]<=0 for z in mg) for i in range(5)],flush=True)
    rr, bad = [], []
    for i,g in enumerate(gs):
        roots = np.roots(np.array(g[::-1],dtype=float))
        if max(abs(roots.imag))>1.e-7 or max(roots.real)>=0:
            bad.append(i)
        else:
            rr.append((np.sort(roots.real),i))
    print("noncertifying numerical profile failures (NOT matroids)",len(bad),
          "first",[(profiles[i],gs[i]) for i in bad[:2]],flush=True)
    if rr:
        z = np.stack([a for a,i in rr])
        print("root ranges among numerically real profiles",
              list(zip(z.min(axis=0),z.max(axis=0))),flush=True)
    if not bad:
        # Construct cuts inside proposed common gaps, but regard them
        # only as certificates after evaluation on every exact vector.
        bounds = [(-1000.,z[:,0].min())] + [
            (z[:,j].max(),z[:,j+1].min()) for j in range(3)]
        if all(lo<hi for lo,hi in bounds):
            cuts = []
            for lo,hi in bounds:
                if lo==-1000.:
                    cuts.append((math.floor(hi)-1,1))
                    continue
                for d in range(1,10001):
                    a = math.floor(lo*d)+1
                    if a/d < hi:
                        q = Fraction(a,d)
                        cuts.append((q.numerator,q.denominator))
                        break
            cuts.append((0,1))
            mv = [margins(g,cuts) for g in gs]
            mins = [min(z[i] for z in mv) for i in range(5)]
            assert len(cuts)==5 and min(mins)>0
            print("ALL-PATH CERTIFICATE: cuts",cuts,"normalization",
                  math.factorial(n0+4),"signed minima",mins,
                  "argmins",[profiles[next(j for j,z in enumerate(mv) if z[i]==mins[i])]
                             for i in range(5)],flush=True)
```
