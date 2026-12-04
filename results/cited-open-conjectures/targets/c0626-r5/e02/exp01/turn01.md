```python
from itertools import product, combinations_with_replacement
from collections import Counter
from functools import lru_cache

# Safe pruning: two disjoint zero triples force a zero 15-set.
# Of the other 23 terms, Davenport in C3^7 + C9 (D=23) gives a zero
# 9- or 18-set. A zero 18-set splits into two positive multiples of 3
# by applying Davenport in C3^8 (D=17) to 17 of its terms. The larger
# part has length 9, 12, or 15, and the reserved triples fill the gap.

def orbit(a):
    for flip, h in product((1,-1), range(3)):
        v = [0]*6
        for i, n in enumerate(a):
            s = (1,-1)[i//3]
            v[3*(s*flip == -1) + (i+s*h)%3] = n
        yield tuple(v)

def local(a):
    d = {(0,0,0)}
    for i, n in enumerate(a):
        s = (1,-1)[i//3]
        for _ in range(n):
            d |= {(j+1,(r+s)%3,(t+i)%3) for j,r,t in d}
    return tuple(tuple(sorted((j,t) for j,r,t in d if r==u)) for u in range(3))

@lru_cache(None)
def combine(d, p):
    return tuple(sorted({(j+k,(t+u)%3) for j,t in d for k,u in p if j+k<=15}))

for extra in (0,1):
    raw = []
    for a in product(range(3), repeat=6):
        if all(a[:3]) or all(a[3:]):
            continue  # three distinct tags of the same sign, plus a reserved zero triple
        if any(a[i] and a[3+j] and (i+j+e)%3==0
               for i,j in product(range(3),repeat=2) for e in {0,extra}):
            continue  # opposite pair plus one extra, disjoint from three zero extras
        raw.append(a)
    reps = sorted({min(orbit(a)) for a in raw},key=lambda a:(sum(a),a))
    # A sign flip fixes residue 0. A shear fixes all tag sums at residue 0.
    # Both operations are used ONLY for the zero word in this pass.
    sig = Counter((sum(a), local(a)[0]) for a in reps)
    kinds = sorted(sig)
    forbid = ({(j,0) for j in range(10,16)} if not extra else
              {(j,0) for j in range(11,16)} | {(j,2) for j in range(10,15)})
    good = []
    def visit(lo,left,remaining,d,idx):
        if not left:
            if remaining==0:
                good.append(idx)
            return
        for i in range(lo,len(kinds)):
            n,p = kinds[i]
            if n*left>remaining:
                break
            if n+(left-1)*kinds[-1][0]<remaining:
                continue
            nd=combine(d,p)
            if forbid.isdisjoint(nd):
                visit(i,left-1,remaining-n,nd,idx+(i,))
    visit(0,8,24,((0,0),),())
    shape = Counter(tuple(kinds[i][0] for i in g) for g in good)
    print("extra",extra,"raw",len(raw),"local orbit reps",len(reps),
          "distinct (size,zero-word profile)",len(kinds),
          "surviving unordered profile multisets",len(good),
          "surviving size shapes",len(shape), flush=True)
    print("profiles: (size, attainable length/tag at signed residue 0, number of reps)")
    for i,p in enumerate(kinds):
        print(i,p,sig[p])
    print("most common surviving shapes",shape.most_common(12))
    print("first surviving multisets",good[:8],flush=True)
```
