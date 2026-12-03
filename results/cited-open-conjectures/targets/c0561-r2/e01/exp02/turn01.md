```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb, prod

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def star(a, b, overlap):
    g = (2*a-2-overlap, overlap, 2*b-1-overlap)
    types = list(product(*(range(v+1) for v in g)))
    table, weights = {}, Counter()
    for B in types:
        u, v, w = B
        x, y = u+v, v+w
        h = (2 if x >= a else
             1 if x <= a-2 and y >= b else
             0 if x <= a-3 and y <= b-2 else None)
        if h is not None:
            weights[h, sum(B)] += prod(C(t, s) for t, s in zip(g, B))
            table[B] = 1 << (sum(B)+2-h)

    # A bit q represents tail rank d+2-q. For a tested core I and
    # prescribed core trace P, compatible B form an integer box.
    @lru_cache(None)
    def box(x, X, y, Y, z, Z):
        if x < X:
            return box(x, x, y, Y, z, Z) | box(x+1, X, y, Y, z, Z)
        if y < Y:
            return box(x, X, y, y, z, Z) | box(x, X, y+1, Y, z, Z)
        if z < Z:
            return box(x, X, y, Y, z, z) | box(x, X, y, Y, z+1, Z)
        return table.get((x,y,z), 0)

    @lru_cache(None)
    def signatures(I):
        x,y,z = I
        sig = {box(i,i+g[0]-x,j,j+g[1]-y,l,l+g[2]-z)
               for i,j,l in product(range(x+1),range(y+1),range(z+1))}
        return tuple(sorted(sig, key=int.bit_count))

    order = sorted(types, key=lambda I: (abs(I[0]+I[1]-(a-1))+I[2], sum(I), I))
    def shattered(n, d, s, first=True):
        m = n-sum(g)
        ans = []
        windows = {}
        for I in order:
            k = s-sum(I)
            if not 0 <= k <= m:
                continue
            if k not in windows:
                windows[k] = tuple(((1 << (d+3-j))-1) ^
                                   ((1 << max(0,d+2-j-(m-k)))-1)
                                   for j in range(k+1))
            if all(sig & win for sig in signatures(I) for win in windows[k]):
                ans.append(I+(k,))
                if first:
                    break
        return ans

    def masses(n,d):
        m = n-sum(g)
        return tuple(sum(w*C(m,d+h-q) for (hh,q),w in weights.items() if hh==h)
                     for h in range(3))

    return g, masses, shattered

g, masses, sh = star(3,2,0)
print("seed: masses at ranks 4,5,6:", masses(16,4))
for s in (5,6):
    orbits = sh(16,4,s,False)
    print("seed shattered", s, "orbits (X-only, overlap, Y-only, tail):",
          orbits, "number of sets:",
          sum(prod(C(t,j) for t,j in zip(g+(9,),I)) for I in orbits))

# Independently expand the seed and directly compute all traces on its
# proposed witness: X={1,...,4}, Y={5,6,7}, S={1,2,8,9,10}.
X,Y,S = 15,112,3 | (7<<7)
ranks = {h:[] for h in (4,5,6)}
for A in range(1<<16):
    h,x,y = A.bit_count(),(A&X).bit_count(),(A&Y).bit_count()
    if (h==6 and x>=3) or (h==5 and x<=1 and y>=2) or (h==4 and x==0 and y==0):
        ranks[h].append(A)
traces = {h:{A&S for A in F} for h,F in ranks.items()}
assert tuple(map(len,ranks.values())) == masses(16,4)
print("direct distinct traces on S by rank:", {h:len(t) for h,t in traces.items()},
      "joint:", len(set.union(*traces.values())))

stats = {d:Counter() for d in range(4,10)}
largest = {}
hits = []
for a in range(2,7):
    for b in range(1,6):
        for o in range(min(2*a-2,2*b-1)+1):
            g, mass, check = star(a,b,o)
            for d in stats:
                if a>d+2 or b>d+1:
                    continue
                for n in range(max(sum(g),2*d+2),4*d+5):
                    row = stats[d]
                    row["tested"] += 1
                    M = sum(mass(n,d))
                    gain = M-comb(n,d)
                    if gain <= 0:
                        continue
                    row["oversize"] += 1
                    witness = check(n,d,d+1)
                    if witness:
                        row["shatters_d+1"] += 1
                    else:
                        hits.append((n,d,a,b,o,M))
                    if d not in largest or gain>largest[d][0]:
                        largest[d] = (gain,n,a,b,o,M,witness)
for d in stats:
    print("d",d,dict(stats[d]),"largest raw excess (gain,n,a,b,o,M,witness):",
          largest.get(d))
print("counterexamples:",len(hits),hits[:10])
```
