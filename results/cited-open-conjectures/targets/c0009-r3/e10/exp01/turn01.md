```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
import numpy as np

# Refine the A,B split using a blue 5-cycle. Any deletion of at most
# four vertices leaves a nonbipartite graph (21 vertices, alpha <= 10).
# Its shortest odd cycle of length L, if L >= 7, has at most two
# neighbors per remaining vertex and at most floor(L/2) per deleted
# vertex. This contradicts the total degree-deficit bound of ten.
print("shortest-cycle degree-sum bounds (L, lower, upper):",
      [(L, 10*L-10, 2*25+4*(L//2-2)) for L in range(7, 26, 2)])
assert all(10*L-10 > 50+4*(L//2-2) for L in range(7, 26, 2))

# Delete all vertices of deficit >= 2. If there are five, all five
# have deficit two: delete four instead. Thus there is a 5-cycle with
# all deficits binary, or with at most one deficit two and the rest zero.
# Minimize total deficit among such cycles for the applicable case.
# Bin i consists of vertices with the same two cycle neighbors as c_i.
# Replacing c_i by a bin-mate shows each has deficit >= deficit(c_i).
def shapes():
    ds = list(product(range(2), repeat=5))
    ds += list(set(permutations((2, 0, 0, 0, 0))))
    seen = set()
    for d in ds:
        t = sum(d)
        for z in range(t//2 + 1):
            # z exceptional vertices have zero cycle neighbors; the
            # others have one. Each missing cycle incidence costs one.
            for singles in combinations_with_replacement(range(5), t-2*z):
                s = tuple(singles.count(i) for i in range(5))
                h = tuple(a+b for a,b in zip(d,s))
                w = tuple(5-sum(h)//2+h[(i+2)%5]+h[(i-2)%5] for i in range(5))
                assert all(w[(i-1)%5]+w[(i+1)%5]+s[i] == 10-d[i] for i in range(5))
                if min(w)<1 or sum(a*b for a,b in zip(d,w))>10:
                    continue
                if any(w[i]+w[(i+2)%5]>10 for i in range(5)):
                    continue
                key = min(tuple((d[j],s[j],w[j]) for j in
                                ((p+k*i)%5 for i in range(5)))
                          for p in range(5) for k in (-1,1))
                if key not in seen:
                    seen.add(key)
                    yield key,z

P = list(shapes())
print("cycle profiles up to dihedral symmetry by (cycle deficit, exceptions):",
      sorted(Counter((sum(v[0] for v in key),z+sum(v[1] for v in key))
                     for key,z in P).items()))
print("profiles without an adjacent degree-ten pair:",
      sum(not any(key[i][0]==key[(i+1)%5][0]==0 for i in range(5)) for key,z in P))
print("highest-deficit profiles (deficit, single-neighbor count, bin size):",
      [(key,z) for key,z in P if sum(v[0] for v in key)>=3])

# Test every ordering of the zero-deficit profile (balanced C5 blow-up)
# by necessary restrictions to triples of consecutive RED classes.
# Locally only class pair {0,2} is blue. For each red outer pair i<j,
# its inward path length starting at i,j extends the best path starting
# at j,k (i<k<j); the reflected recurrence exchanges left and right.
def longest(words):
    n,b = words.shape
    row = np.ones((n,b), dtype=np.uint8)
    col = row.copy()
    for d in range(1,n):
        red = np.abs(words[:-d]-words[d:]) != 2
        f = (col[d:]+1)*red
        g = (row[:-d]+1)*red
        np.maximum(row[:-d],f,out=row[:-d])
        np.maximum(col[d:],g,out=col[d:])
    return np.maximum(row.max(axis=0),col.max(axis=0))

rank = (0,10,1,9,2,8,3,7,4,6,5)
def direct(w):
    for sub in combinations(range(len(w)),11):
        for r in (rank, tuple(10-x for x in rank)):
            if all(abs(w[sub[i]]-w[sub[j]])!=2 for i,j in zip(r,r[1:])):
                return True
    return False

places = np.array(list(combinations(range(15),5)))
choices = np.array(list(combinations(range(10),5)))
hist = Counter()
allowed = Counter()
for start in range(0,len(places),20):
    mid = places[start:start+20]
    rest = np.array([sorted(set(range(15))-set(v)) for v in mid])
    a = np.full((len(mid),len(choices),15),2,dtype=np.int8)
    np.put_along_axis(a,mid[:,None,:],1,axis=2)
    np.put_along_axis(a,rest[:,choices],0,axis=2)
    w = np.ascontiguousarray(a.reshape(-1,15).T)
    length = longest(w)
    if start==0:
        assert all((length[j]>=11)==direct(w[:,j].tolist()) for j in range(0,w.shape[1],113))
    vals,counts = np.unique(length,return_counts=True)
    hist.update({int(v):int(c) for v,c in zip(vals,counts)})
    good = w[:,length<=10]
    if good.size:
        first = np.argsort(np.stack([(good==i).argmax(axis=0) for i in range(3)]),axis=0)
        last = np.argsort(np.stack([(good[::-1]==i).argmax(axis=0) for i in range(3)]),axis=0)
        allowed.update((tuple(f),tuple(l)) for f,l in zip(first.T.tolist(),last.T.tolist()))
assert sum(hist.values())==comb(15,5)*comb(10,5)
print("balanced profile: local longest reflective path histogram:",sorted(hist.items()))
print("avoiding triple words by (first order from left, first order from right):",sorted(allowed.items()))
orders = list(permutations(range(5)))
def restriction(order,i):
    tri = ((i-1)%5,i,(i+1)%5)
    return tuple(tri.index(v) for v in order if v in tri)
compatible = [(f,l) for f in orders for l in orders
              if all((restriction(f,i),restriction(l,i)) in allowed for i in range(5))]
print("compatible global first/last order pairs out of",len(orders)**2,":",len(compatible))
```
