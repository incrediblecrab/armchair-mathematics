```python
from itertools import product, combinations
from collections import Counter, defaultdict
from math import comb, prod

# Independent check on JUST the two full columns: no capacity-5 or light cell.
# Each column total must be a multiple of 9, at most 32. To total 45
# the only ordered possibilities are (18,27) and (27,18).
F = range(3)
vec = list(product(F, repeat=4))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b)) % 3
def norm(a):
    s = next((v for v in a if v),0)
    return tuple(s*v % 3 for v in a)
points = sorted({norm(v) for v in vec if any(v)})
W = Counter()
usage = Counter()
by = defaultdict(list)
for h in product(range(9),repeat=4):
    if sum(h) in (18,27):
        by[sum(h),(h[0]-h[1])%9,(h[2]-h[3])%9].append(
            (h,prod(comb(8,t) for t in h)))
for (n,d,e), hs in by.items():
    for h,wh in hs:
        for j,wj in by.get((45-n,(-d)%9,(-e)%9),()):
            # Residue coordinates: first three first-column usages and
            # combined row-0 usage u. Combined row residues are u,u,-u,-u.
            a,b,c = (v%3 for v in h[:3])
            u = (h[0]+j[0])%3
            k = (a,b,c,u)
            assert tuple(v%3 for v in h+j) == (
                a,b,c,(-a-b-c)%3,(u-a)%3,(u-b)%3,(-u-c)%3,(a+b+c-u)%3)
            W[k] += wh*wj
            usage[k] += 1
zero = (0,)*4
assert W[zero]==0
missing = sorted(set(points)-{norm(v) for v in W})
plane_normals = [p for p in points if all(dot(p,m) for m in missing)]
print("64-term core: admissible usage tables, indexed base hits, realized vectors:",
      sum(usage.values()),sum(W.values()),len(W))
print("missing projective points in (a,b,c,u):",missing)
print("normals of wholly realized projective planes:",plane_normals)

kernels = {tuple(vec):0}
for p in points:
    kernels[tuple(v for v in vec if dot(p,v)==0)] = 1
for p,q in combinations(points,2):
    kernels[tuple(v for v in vec if dot(p,v)==dot(q,v)==0)] = 2
assert Counter(kernels.values()) == {0:1,1:40,2:130}
for rank in range(3):
    Ns = [sum(W[v] for v in ker) for ker,r in kernels.items() if r==rank]
    print("tag rank, kernels, min and max indexed N45, zero kernels:",
          rank,len(Ns),min(Ns),max(Ns),Ns.count(0))
    assert min(Ns)>0
# A blocker on the empty set of light cells excludes every superset.
print("19-cell profiles excluded (specified columns):",4*comb(15,10),
      "unexcluded:",0)
```
