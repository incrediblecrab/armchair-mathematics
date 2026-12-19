```python
from itertools import product, permutations
from collections import defaultdict, Counter
from functools import lru_cache

# Representatives from the first screen, in binary vertex order.
boxes = [(0,7,7,7,7,7,7,0), (0,7,7,6,7,6,6,1),
         (0,7,7,5,7,5,5,2), (1,6,6,6,6,6,6,1)]
P = [tuple(sum(((i >> p[b]) & 1) << b for b in range(3)) ^ f
           for i in range(8)) for p in permutations(range(3)) for f in range(8)]
def canon(t):
    return min(tuple(t[i] for i in p) for p in P)

# Normalize the bulk tag to 0 locally; this preserves every even-length
# tag sum. y is the guaranteed prefix of even local zero-tag lengths.
local = []
for B in range(34):
    for mask in range(8):
        tags = tuple(t for t in (1,2,3) if mask >> (t-1) & 1)
        if B == 0 and tags:
            continue
        A = B + len(tags)
        attainable = set()
        for bits in product(range(2),repeat=len(tags)):
            xor = 0
            for t,bit in zip(tags,bits):
                if bit: xor ^= t
            if xor == 0:
                attainable.update(range(sum(bits),sum(bits)+B+1))
        if 32 in attainable:
            continue
        x = next(j-1 for j in range(1,9) if 4*j not in attainable)
        y = next(j-1 for j in range(1,17) if 2*j not in attainable)
        local.append((x,y,A,mask))
def popcap(x,y):
    return max(a for u,v,a,_ in local if u<=x and v<=y)
print("maximum local populations by even capacity, before first-screen cap:",
      [popcap(7,y) for y in range(16)])

# Every witness w in these units uses 2*w_i original terms at vertex i.
faces = defaultdict(list)
for a in product(range(16), repeat=4):
    h = sum(a)
    if h % 16 == 0:
        faces[h,(a[1]+a[3])%16,(a[2]+a[3])%16].append(a)
W = [u+v for (h,y,z),us in faces.items() for u in us
     for v in faces.get((48-h,-y%16,-z%16),())]
print("even-count projected witnesses with cap 30:",len(W))

maximal = set()
for X in boxes:
    Y = tuple(max(v for u,v,_,_ in local if u<=x) for x in X)
    W0 = [w for w in W if all(a<=b for a,b in zip(w,Y))]
    ix = [[0]*(b+1) for b in Y]
    for k,w in enumerate(W0):
        for i,j in enumerate(w):
            ix[i][j] |= 1<<k
    for row in ix:
        for j in range(1,len(row)): row[j] |= row[j-1]
    pool = (1<<len(W0))-1
    @lru_cache(None)
    def hit(t):
        h = pool
        for i,b in enumerate(t):
            h &= ix[i][b]
            if not h: return False
        return bool(h)
    F = [[popcap(x,j) for j in range(b+1)] for x,b in zip(X,Y)]
    top = sum(row[-1] for row in F)
    counts = [0,0,0]
    def walk(t,slack):
        i = len(t)
        if i==8:
            counts[0] += 1
            if hit(t): return
            counts[1] += 1
            if any(j<Y[k] and not hit(t[:k]+(j+1,)+t[k+1:])
                   for k,j in enumerate(t)):
                return
            counts[2] += 1
            maximal.add(canon(tuple(zip(X,t))))
            return
        for j in range(Y[i],-1,-1):
            left = slack-F[i][-1]+F[i][j]
            if left<0: break
            walk(t+(j,),left)
    walk((),top-191)
    print("box",X,"eligible even boxes / misses / maximal misses:",counts)
print("maximal joint-box orbits:",len(maximal))
hist = Counter()
for t in maximal:
    hist[sum(popcap(x,y) for x,y in t)] += 1
print("histogram by maximum total population:",sorted(hist.items()))
for t in sorted(maximal,key=lambda t:(-sum(popcap(x,y) for x,y in t),t))[:32]:
    print("even cap",tuple(y for x,y in t),"population cap",
          tuple(popcap(x,y) for x,y in t))
```
