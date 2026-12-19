```python
from itertools import combinations
from collections import Counter
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def build(n):
    V = list(combinations(range(n), 2))
    K = tuple(sum(1 << j for j,w in enumerate(V) if not set(v).intersection(w)) for v in V)
    m = len(K)
    S = sum(1 << j for j,v in enumerate(V) if 0 in v)
    J = tuple(a | (((S >> j) & 1) << m) for j,a in enumerate(K)) + (S,)
    return V,K,J

def path_census(V,J):
    # Three vertex orbits under permutations fixing label 0.
    m = len(V)
    orbit = [(V.index((0,1)),len({v for v in V if 0 in v})),
             (V.index((1,2)),len({v for v in V if 0 not in v})), (m,1)]
    total = [0]*6
    for start,multiplicity in orbit:
        z = [0]*6
        def dfs(v,forbidden,k):
            z[k-1] += 1
            if k < 6:
                later = forbidden | J[v] | (1 << v)
                for w in bits(J[v] & ~forbidden):
                    dfs(w,later,k+1)
        dfs(start,0,1)
        total = [a + multiplicity*b for a,b in zip(total,z)]
    return total,z

def restricted(K,J):
    n = len(J)
    m = len(K)
    F = (1 << m)-1
    assert m < 64
    cl = [a | (1 << i) for i,a in enumerate(J)]
    nb = [list(bits(a)) for a in cl]
    D = max(map(len,nb))
    nb = np.array([a+[a[0]]*(D-len(a)) for a in nb],dtype=np.intp)
    tabs = []
    for h in range(0,m,8):
        t = [0]*256
        for z in range(1,256):
            b = z & -z
            j = h+b.bit_length()-1
            t[z] = t[z^b] | ((K[j] | (1 << j)) if j < m else 0)
        tabs.append(np.array(t,dtype=np.uint64))
    c = np.array(cl,dtype=np.uint64)
    safe = np.uint64(F) & ~(c[:,None] | c[None,:])
    E = safe.copy()
    hist = []
    while True:
        hist.append(sum(int(z).bit_count() for z in E.flat))
        reply = np.zeros_like(E)
        for h,t in enumerate(tabs):
            reply |= t[(E >> (8*h)) & 255]
        one = np.bitwise_and.reduce(reply[nb],axis=1)
        new = safe & np.bitwise_and.reduce(one.T[nb],axis=1).T
        if np.array_equal(new,E):
            openings = [int(E[i,j]).bit_count() for i in range(n) for j in range(i,n)]
            return hist,Counter(openings)
        E = new

# At most 12 pair labels plus the distinguished 0 occur on any P6.
# Every smaller member of the family is an induced subgraph of this host.
V,K,J = build(13)
pc,root = path_census(V,J)
assert pc[-1] == root[4] == 0
print("13 labels: all ordered induced P1..P6 in J, and those starting at x:",pc,root,flush=True)

for n in range(5,12):
    V,K,J = build(n)
    h,opening = restricted(K,J)
    if n >= 6:
        assert 0 not in opening
        # A matching of three pairs meeting label 0 also dominates x.
        D = [V.index(t) for t in ((0,1),(2,3),(4,5))]
        assert (J[D[0]]|J[D[1]]|J[D[2]]|sum(1<<j for j in D)) == (1<<len(J))-1
    print("labels",n,"core/extension order",len(K),len(J),
          "restricted ordered-pair evasion history",h,
          "escaping robber starts per unordered opening",dict(sorted(opening.items())),flush=True)

# For n>11 take as evasion certificate the permutation types of surviving
# states on 11 labels (permutations fix 0). A state and any joint cop move
# involve at most 1+2*(2+1+2)=11 labels. Embed them in one 11-label set:
# its certified reply also stays in the lifted set of surviving types.
# Every cop opening embeds in such a set and has an escaping start there.
print("largest label footprint of (distinguished label, old cops, robber, new cops):",
      1+2*(2+1+2))
```
