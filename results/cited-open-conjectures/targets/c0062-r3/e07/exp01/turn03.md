```python
from pathlib import Path
from functools import cache
from collections import Counter
import gzip, pickle, time

path, = Path(".").glob("mac13-*/F.pkl.gz")
with gzip.open(path, "rb") as fp:
    F = pickle.load(fp)

@cache
def stats(a,m):
    f = F[a,m]
    return (sum(sum(abs(x) for x in row) for row in f),
            max(len(row)-1 for row in f))

# Keep q as a polynomial variable. Evaluation t=2^w is injective for
# each difference tested: its coefficient l1 norm is strictly below 2^w.
maxnorm = max(stats(a,m)[0] for a,m in F)
w = (maxnorm + 2**13 * maxnorm**2).bit_length()+1

@cache
def enc(a,m):
    return tuple(sum(x << (w*j) for j,x in enumerate(row) if x)
                 for row in F[a,m])

@cache
def rect(a,r):
    return tuple((a[i]-j-1, 1+sum(x>j for x in a[i+1:]))
                 for i in range(r) for j in range(a[r-1]))

def cut(a,m,r):
    b = a[r-1]
    assert m[r-1]>=b
    return tuple(x-b for x in a[:r] if x>b), tuple(x-b for x in m[:r] if x>b)

def verify(a,m,r):
    top,tar = cut(a,m,r)
    f,g = enc(top,tar),enc(a[r:],m[r:])
    z = [0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            z[i+j] += x*y
    for A,B in rect(a,r):
        old = z
        z = old+[0]*A
        for i,x in enumerate(old):
            z[i+A] -= x << (w*B)
    assert tuple(z)==enc(a,m), (a,m,r)

counts=Counter()
remaining=[]
for a,m in F:
    rs=[r for r in range(1,len(a)+1) if sum(a[:r])==sum(m[:r])]
    for r in rs:
        verify(a,m,r)
        counts[sum(a)] += 1
    if sum(a)==13 and len(a)>1 and not rs:
        remaining.append((a,m))
print("Bivariate F split identities by size:",sorted(counts.items()),"total",sum(counts.values()))
print("Max F l1 norm, encoding bits:",maxnorm,w)
print("Size-13 remaining:",len(remaining))
print("Distribution of L=max(0,deg_t(F)-13):",
      sorted(Counter(max(0,stats(*key)[1]-13) for key in remaining).items()))
print("Finite lattice workload in remaining pairs (knots, fixed-s lines, quadrant simplex nodes):",
      sum(len(F[key])-1 for key in remaining),
      sum((len(F[key])-1)*(1+max(0,stats(*key)[1]-13)) for key in remaining),
      sum((len(F[key])-1)*91 for key in remaining))
a,m,r=(4,2,2),(3,3,1,1),2
print("Example split:",(a,m,r),"reduced",cut(a,m,r),(a[r:],m[r:]),
      "smaller F:",F[cut(a,m,r)],F[a[r:],m[r:]],"rectangle (arm,leg+1):",rect(a,r))
```
