```python
from functools import lru_cache
from itertools import product
import numpy as np

# Rung i is (P_i,A_i), inner first. H has color 0 and sees all P_i.
# Both rings have cycle edges; each rung is an edge. In annular cell i,
# r uses diagonal A_i--P_{i+1}; l uses P_i--A_{i+1}.
# A guard replaces the diagonal by a path, joins both remaining corners
# (poles) to the entire path, and stellates every resulting cell triangle.
# Uppercase guards use the r diagonal, lowercase guards the l diagonal.
# S/s, E/e, O/o use path lengths 1, 2, 3 respectively.
C = range(4)
R = list(product(C, repeat=2))
U = np.uint64
bits = range(16)
allowed = np.array([[bool(m & (1 << p)) for p,a in R] for m in bits], dtype=U)
alphabet = "rlSsEeOo"

def guard(x, y, p, q, length):
    if x in (p,q) or y in (p,q):
        return False
    if p == q:
        return length >= 2 or x != y
    return (x == y) == (length % 2 == 0)

# A degree-three stellation vertex requires a rainbow triangle. Conversely
# its missing fourth color satisfies each corner as well as the new vertex.
for length in (1, 2, 3, 4, 5):
    for x,y,p,q in product(C, repeat=4):
        ok = False
        for inside in product(C, repeat=length-1):
            path = (x,) + inside + (y,)
            if all(len({pole,a,b}) == 3 for pole in (p,q)
                   for a,b in zip(path,path[1:])):
                ok = True
                break
        assert ok == guard(x,y,p,q,length)

G = {}
for g in alphabet[2:]:
    length = {"s":1, "e":2, "o":3}[g.lower()]
    t = np.zeros((16,16), dtype=U)
    for i,(p,a) in enumerate(R):
        for j,(q,b) in enumerate(R):
            args = (a,q,p,b) if g.isupper() else (p,b,a,q)
            t[i,j] = guard(*args,length)
    G[g] = t[None,:,:] * allowed[:,None,:]

T = {}
for left,right in product("rl",repeat=2):
    t = np.zeros((16,16,16),dtype=U)
    for i,(p,a) in enumerate(R):
        for j,(q,b) in enumerate(R):
            for k,(s,d) in enumerate(R):
                inner = {0,b,p,s}
                outer = {q,a,d}
                (inner if left == "r" else outer).add(a if left == "r" else p)
                (inner if right == "l" else outer).add(d if right == "l" else s)
                t[i,j,k] = len(inner) >= 3 and len(outer) >= 3
    T[left+right] = t

# For a maximal bare run, its two end rungs touch guards and need no
# retirement test. Inside it, keep both consecutive rung colors (256 states).
# Mask channel m counts assignments using only inner colors from m: this
# invertible subset transform retains the exact seen-mask histogram.
@lru_cache(None)
def bare_states(w):
    if len(w) == 1:
        return (np.eye(16,dtype=U)[None,:,:,None] *
                allowed[:,None,None,:])
    return np.einsum("mhij,ijk->mhjk",bare_states(w[:-1]),T[w[-2:]]) * allowed[:,None,None,:]

@lru_cache(None)
def bare(w):
    return bare_states(w).sum(axis=2,dtype=U)

def matrix(w):
    i = next(i for i,g in enumerate(w) if g in G)
    w = w[i:] + w[:i]
    M = G[w[0]]
    i = 1
    while i < len(w):
        j = i+1
        if w[i] in G:
            B = G[w[i]]
        else:
            while j < len(w) and w[j] not in G:
                j += 1
            B = bare(w[i:j])
        M = M @ B
        i = j
    return M

def histogram(counts):
    a = list(map(int,counts))
    for b in (1,2,4,8):
        for m in bits:
            if m & b:
                a[m] -= a[m^b]
    assert min(a) >= 0
    return [sum(a[m] for m in bits if m.bit_count()==k) for k in range(5)]

# rl is exactly the bare degree-three outer junction. Enumerate every such
# word up to rotation, not reflection. Closing traces for powers 1 and 2
# counts extendible labeled rung assignments, not guard-interior extensions.
# With at most 12 rungs, all counts are bounded by 16^12 < 2^64.
for n in range(3,7):
    number = 0
    zero = [0,0]
    best = [None,None]
    for tail in product(alphabet,repeat=n-2):
        w = "rl"+"".join(tail)
        if not any(g in G for g in w):
            continue
        if any((w[i:]+w[:i]).startswith("rl") and (w[i:]+w[:i]) < w
               for i in range(1,n)):
            continue
        M = matrix(w)
        number += 1
        for k,f in enumerate((np.trace(M,axis1=1,axis2=2),
                              np.einsum("mij,mji->m",M,M))):
            h = histogram(f)
            valid = h[3]+h[4]
            zero[k] += int(valid == 0)
            item = (valid,w,h)
            if best[k] is None or item < best[k]:
                best[k] = item
    print("period",n,"cyclic words",number,"zero counts for powers 1,2",zero,
          "minima (valid,word,hist by hub diversity)",best,flush=True)
```
