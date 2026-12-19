```python
from itertools import accumulate, islice
from collections import Counter

n = 6
zero = (0,) * n
seed = ((3,2,1,0,0,0), (2,1,1,0,0,0), (4,3,2,1,0,0))
pi = (2,4,0,5,1,3)  # zero-based
def add(x,y):
    return tuple(a+b for a,b in zip(x,y))
def triple_add(t,u):
    return tuple(add(x,y) for x,y in zip(t,u))

# Free gap parameters: five excess lambda gaps, then five mu gaps.
gen = []
for k in range(10):
    b = tuple(int(k >= 5 and i <= k-5) for i in range(n))
    w = tuple(b[i] for i in pi)
    gaps = [max(0,w[i+1]-w[i]) + int(i == k) for i in range(n-1)]
    a = tuple(sum(gaps[i:]) for i in range(n))
    gen.append((a,b,add(a,w)))

# Enumerate LR tableaux row by row. Store their interior hive coordinates
# H(i,j) = |lambda[:j]| + number of letters <= i in the first j rows.
def hives(triple):
    l,m,v = triple
    L = (0,*accumulate(l))
    def rows(r,prev,used,h):
        if r == n:
            if used == m:
                yield h
            return
        width = v[r]-l[r]
        def fill(k,rem,row):
            if k == r+1:
                if rem == 0:
                    u = add(used,row+(0,)*(n-len(row)))
                    j = r+1
                    extra = tuple(L[j]+sum(u[:i]) for i in range(1,j)) if j<n else ()
                    yield from rows(r+1,row,u,h+extra)
                return
            hi = min(rem,m[k]-used[k])
            if k:
                hi = min(hi,used[k-1]-used[k])
            if r:
                hi = min(hi,l[r-1]+sum(prev[:k])-l[r]-(width-rem))
            for z in range(rem if k==r else 0,hi+1):
                yield from fill(k+1,rem-z,row+(z,))
        yield from fill(0,width,())
    yield from rows(0,(),zero,())

def slacks(t,x):
    l,m,v = t
    L,U,V = [(0,*accumulate(z)) for z in (l,m,v)]
    H = {(0,j):L[j] for j in range(n+1)}
    H.update({(j,j):V[j] for j in range(n+1)})
    H.update({(i,n):L[n]+U[i] for i in range(n+1)})
    H.update(zip(((i,j) for j in range(2,n) for i in range(1,j)),x))
    s = []
    for j in range(2,n+1):
        for i in range(1,j):
            s.extend((H[i,j]-H[i-1,j]-H[i,j-1]+H[i-1,j-1],
                      H[i-1,j-1]-H[i-1,j-2]-H[i,j]+H[i,j-1],
                      H[i,j-1]-H[i-1,j-1]-H[i+1,j]+H[i,j]))
    return tuple(s)

P = list(hives(seed))
assert len(P)==3 and all(min(slacks(seed,p))>=0 for p in P)
print("seed interior points (j first, then i):",P)
G = []
for k,t in enumerate(gen):
    g, = hives(t)
    G.append(g)
    s = slacks(t,g)
    assert min(s)>=0
    print("generator",k,"triple",t,"hive",g,"positive rhombi",
          tuple(i for i,z in enumerate(s) if z>0))

good = set()
hist = Counter()
for mask in range(1<<10):
    t = seed
    shift = (0,)*10
    for k in range(10):
        if mask>>k & 1:
            t = triple_add(t,gen[k])
            shift = add(shift,G[k])
    points = list(islice(hives(t),4))
    assert len(points)>=3
    if len(points)==3:
        assert set(points)=={add(p,shift) for p in P}
        good.add(mask)
    hist[(mask.bit_count(),len(points))]+=1
assert all(mask^(1<<k) in good for mask in good for k in range(10) if mask>>k&1)
maxgood = sorted(mask for mask in good if not any(mask|1<<k in good
                  for k in range(10) if not mask>>k&1))
minbad = sorted(mask for mask in range(1024) if mask not in good and
                all(mask^(1<<k) in good for k in range(10) if mask>>k&1))
print("support size: exactly 3, at least 4")
for k in range(11):
    print(k,hist[k,3],hist[k,4])
print("exactly-three supports:",len(good),"maximal masks:",maxgood)
print("minimal at-least-four masks:",minbad)
```
