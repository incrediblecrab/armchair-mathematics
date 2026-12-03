```python
from collections import Counter, defaultdict
from itertools import product
from math import comb, prod

n = 8197
w = [1]
for k in range(n // 2):
    q, rem = divmod(-w[-1] * (n-k), k+1)
    assert rem == 0
    w.append(q)
assert w[-1] == (-1)**4098 * comb(n, 4098)
w2 = [b*(n-2*k)**2 for k, b in enumerate(w)]

# At cut 4070 the sieve counted two representatives. Both are identified
# without the checkpoint: the zero and all-one prefixes pass every cut,
# since each cut is an alternating difference of a polynomial of degree <= 2.
roots = [(b, ()) for b in (0, 1)]
a = 4070
for r in (4086, 4098):
    p = n-r
    assert all(w[k] % p == 0 for k in range(r+1, len(w)))
    def dot(ds, start, row):
        return sum(d * (row[k] % p) for k,d in enumerate(ds, start)) % p
    mid = (a+r)//2
    left = defaultdict(list)
    for ds in product((-1,0,1), repeat=mid-a):
        left[dot(ds,a+1,w), dot(ds,a+1,w2)].append(ds)
    right = [(dot(ds,mid+1,w), dot(ds,mid+1,w2), ds)
             for ds in product((-1,0,1), repeat=r-mid)]
    out = []
    for b, tail in roots:
        prefix = (b,)*4071 + tail
        x,y = dot(prefix,0,w), dot(prefix,0,w2)
        for u,v,ds in right:
            for ls in left.get(((-x-u)%p,(-y-v)%p), ()):
                ext = tail+ls+ds
                if b or next((d for d in ext if d), 1) == 1:
                    out.append((b,ext))
    roots,a = out,r
    print("cut",r,"by baseline",sorted(Counter(b for b,_ in roots).items()))
assert len(roots) == len(set(roots)) == 239

Q = 1000003
fixed = [sum(row[:4071]) for row in (w,w2)]
rows = []
for b,tail in roots:
    d = (b,)*4071 + tail
    z,t = (b*s + sum(v*c for v,c in zip(tail,row[4071:],strict=True))
           for s,row in zip(fixed,(w,w2)))
    rows.append((z,t))
    if z == 0 or t == 0:
        print("integer survivor: nonzero trits",sum(v!=0 for v in d),
              "centered even moments",(z,t))
assert rows.count((0,0)) == 1
others = [pair for pair in rows if pair != (0,0)]
print("excluded:",len(others),"products of their row residues modulo",Q,
      tuple(prod(pair[j]%Q for pair in others)%Q for j in (0,1)))
```
