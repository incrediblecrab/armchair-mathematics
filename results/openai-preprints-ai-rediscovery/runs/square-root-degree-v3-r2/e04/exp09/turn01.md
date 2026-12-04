```python
from itertools import product, combinations_with_replacement
from math import comb
from collections import defaultdict, Counter

# Exact Boolean slice enumeration in the product binomial basis.
# A coefficient indexed by a has multilinear degree sum(a), since
# binom(weight,a) is the elementary symmetric polynomial of degree a.
def extend(indices, polys, m, d=5, cap=150000):
    m0=len(indices)
    keys=[tuple(j for j,a in enumerate(indices) if sum(a)+k>d)
          for k in range(m+1)]
    tables=[]
    for key in keys:
        tab=defaultdict(list)
        for f in polys:
            tab[tuple(f[j] for j in key)].append(f)
        tables.append(tab)
    out=[]
    def walk(ds):
        k=len(ds)
        if k==m+1:
            out.append(tuple(x for row in ds for x in row))
            if len(out)>cap: raise OverflowError
            return
        base=tuple(sum(comb(k,i)*ds[i][j] for i in range(k))
                   for j in range(m0))
        for f in tables[k].get(tuple(base[j] for j in keys[k]),()):
            walk(ds+[tuple(x-y for x,y in zip(f,base))])
    walk([])
    return [a+(k,) for k in range(m+1) for a in indices],out

def active(ix,f):
    return tuple(any(a[j] and c for a,c in zip(ix,f)) for j in range(len(ix[0])))

single={}
for n in range(1,13):
    single[n]=extend([()],[(0,),(1,)],n)
print("one block, slice counts",[(n,len(o)) for n,(_,o) in single.items()])
for a in range(6,12):
    b=12-a
    ix,fs=extend(*single[a],b)
    print("two blocks", (a,b),len(fs), Counter(active(ix,f) for f in fs))
for blocks in ((6,3,3),(6,4,2),(6,5,1),(5,5,2),(5,4,3),(4,4,4),
               (7,3,2),(7,4,1),(8,2,2),(8,3,1)):
    a,b,c=blocks
    try:
        # Count complete first-order slice pairs before attempting the third block.
        ix,fs=extend(*single[a],b)
        keys=Counter(tuple(v for v,z in zip(f,ix) if sum(z)==5) for f in fs)
        print("three-block diagnostic",blocks,"starting slices",len(fs),
              "compatible ordered pairs",sum(k*k for k in keys.values()))
    except OverflowError: print("slice cap",blocks)
```
