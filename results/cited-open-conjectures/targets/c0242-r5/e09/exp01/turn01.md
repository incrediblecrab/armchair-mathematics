```python
from itertools import product
from collections import Counter, defaultdict
from math import comb
from sympy import prevprime

n = 8211
T = (-1, 0, 1)
def rows(N, k):
    return ((-1)**k * comb(N, k),
            (-1)**k * comb(N-2, k-1) if k else 0)

def residues(word, columns, p):
    b = sum(x*c[0] for x,c in zip(word, columns))
    h = sum(x*c[1] for x,c in zip(word, columns))
    return b % p, h % p

# Check the D classification independently, allowing all nine values per entry.
uv = [rows(13,k) for k in range(7)]
L = defaultdict(list)
for d in product(range(-4,5), repeat=3):
    L[residues(d, uv[:3], 4099)].append(d)
Ds = []
for d in product(range(-4,5), repeat=4):
    b,h = residues(d, uv[3:], 4099)
    Ds.extend(l+d for l in L.get((-b%4099,-h%4099), ()))
assert set(Ds) == {(0,0,0,3*y,3*y,y,0) for y in T}
print("D solutions", sorted(Ds))

p = 8191
c = [rows(n,k) for k in range(21)]
ext = defaultdict(list)
for w in product(T, repeat=7):
    ext[residues(w,c[14:],p)].append(w)
idx2 = [[k for k in range(n//2+1) if (k & n) == k],
        [k for k in range(1,n//2+1) if ((k-1) & (n-2)) == k-1]]
assert max(map(max,idx2)) <= 20
seedcounts, modcounts, paritycounts = Counter(), Counter(), Counter()
S = []
for d in sorted(Ds):
    y = d[5]
    opts = [[(x,z,t) for x,z,t in product(T,repeat=3) if x-z-2*t==di] for di in d]
    for v in product(*opts):
        lo = tuple(q[0] for q in v) + tuple(q[1] for q in reversed(v))
        if lo[1] or lo[2] != -lo[0]:
            continue
        hi = tuple(q[2] for q in v)
        seedcounts[y] += 1
        b,h = residues(lo,c[:14],p)
        for w in ext.get((-b%p,-h%p), ()):
            modcounts[y] += 1
            a = lo+w
            if any(sum(a[k] for k in ix)%2 for ix in idx2):
                continue
            paritycounts[y] += 1
            S.append((a,hi))
print("counts (y, linked, mod8191, also mod2)", [(y,seedcounts[y],modcounts[y],paritycounts[y]) for y in T])
assert [seedcounts[y] for y in T] == [720,5625,720]
assert len(S) == len(set(S))
print("after parity: distinct low prefixes",len({a for a,_ in S}),"zero low",sum(not any(a) for a,_ in S))

# Extend all seeds, including zero, to the next large prime's endpoint.
p = int(prevprime(8191))
r = n-p
assert r == 32
cols = [rows(r,k) for k in range(r+1)]
E = defaultdict(list)
for w in product(T, repeat=r-20):
    E[residues(w,cols[21:],p)].append(w)
S32 = []
for a,hi in S:
    b,h = residues(a,cols[:21],p)
    S32.extend((a+w,hi) for w in E.get((-b%p,-h%p), ()))
print("mod",p,"prefix-tail pairs",len(S32))

# Both rows mod 4093: row 25 at 0..25 and -2 times row 25 at 4093..4105.
p = 4093
r = n-2*p
assert r == 25
cols = [rows(r,k) for k in range(r+1)]
Ctail = [(-2*b,-2*h) for b,h in cols[:13]]
E = defaultdict(list)
for w in product(T,repeat=6):
    E[residues(w,Ctail[:6],p)].append(w)
joined = []
for a,hi in S32:
    b,h = residues(a[:26]+hi,cols+Ctail[6:],p)
    joined.extend((a,w+hi) for w in E.get((-b%p,-h%p), ()))
print("also mod 4093",len(joined),"zero low",sum(not any(a) for a,_ in joined),
      "zero high",sum(not any(h) for _,h in joined))
def enc(w):
    return ''.join('-0+'[x+1] for x in w)
print("representatives (first 20, normalized by first nonzero sign)")
norm = [(a,h) for a,h in joined if next((x for x in a+h if x),1)==1]
for a,h in norm[:20]:
    print(enc(a),enc(h))
```
