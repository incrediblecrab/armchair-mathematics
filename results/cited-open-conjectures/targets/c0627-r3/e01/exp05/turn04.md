```python
import itertools as it
import time
from functools import lru_cache
from collections import Counter

# Complete the q=4 marked search on all 4512 bulk-only misses.
# A mark can be any of the 192 elements above the three quotient points,
# independently of the bulk, and repeated marks are allowed.
F = (1 << 64) - 1
def pack(a):
    x,y,z = a
    return (x % 4) + 4*(y % 4) + 16*(z % 4)
def coords(v):
    return (v % 4, v//4 % 4, v//16)
def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m -= u

add = [[pack(x+y for x,y in zip(coords(a),coords(b))) for b in range(64)]
       for a in range(64)]
neg = [r.index(0) for r in add]
cube = [pack((t>>j)&1 for j in range(3)) for t in range(8)]
@lru_cache(maxsize=150000)
def move(m,v):
    if not v or m == F:
        return m
    return sum(1 << add[v][x] for x in bits(m))
@lru_cache(maxsize=150000)
def plus(a,b):
    if not a or not b:
        return 0
    if a.bit_count()+b.bit_count()>64:
        return F
    if a.bit_count()>b.bit_count():
        a,b = b,a
    s = 0
    for v in bits(a):
        s |= move(b,v)
        if s == F:
            break
    return s
@lru_cache(None)
def opp(m):
    return sum(1 << neg[x] for x in bits(m))

rows = []
for m in range(256):
    r = [1]+[0]*20
    for t in bits(m):
        v = cube[t]
        for n in range(20,0,-1):
            for d,step in enumerate((v,add[v][v],neg[v]),1):
                if d<=n:
                    r[n] |= move(r[n-d],step)
    rows.append(r)

by = [[m for m in range(256) if m.bit_count()==k] for k in range(9)]
# Simultaneously signed-permute the three binary cube coordinates, then
# translate flipped coordinates by 1. Translation preserves length-20 sums.
transforms = []
for p in it.permutations(range(3)):
    for flip in range(8):
        f = [flip ^ sum(((t>>p[j])&1)<<j for j in range(3)) for t in range(8)]
        transforms.append([sum(1<<f[t] for t in bits(m)) for m in range(256)])
@lru_cache(None)
def first_two(a,b):
    out = []
    for h in range(6):
        s = 0
        for j in range(h+1):
            s |= plus(rows[a][4*j],rows[b][4*(h-j)])
        out.append(s)
    return out

covered = set()
reps = []
for prof in ((1,1,8),(1,4,5),(2,4,4)):
    for a,b,c in it.product(*(by[k] for k in prof)):
        T = a,b,c
        if T in covered or any(prof[i]==prof[i+1] and T[i]>T[i+1] for i in (0,1)):
            continue
        pair = first_two(a,b)
        if any(pair[5-j] & opp(rows[c][4*j]) for j in range(6)):
            continue
        orb = {u for f in transforms for u in it.permutations((f[a],f[b],f[c]))}
        assert not orb & covered
        covered.update(orb)
        reps.append((T,len(orb)))
assert len(covered) == 4512
print("bulk-miss orbits",len(reps),"sizes",Counter(w for _,w in reps),flush=True)

deadline = time.monotonic()+210
class Budget(Exception):
    pass
def marked(T):
    A,B,C = (rows[m] for m in T)
    @lru_cache(None)
    def target(i,j,k):
        # Mask of marked kernel sums completable to a 20-term zero sum.
        s = 0
        for a in range((-i)%4,21-i-j-k,4):
            for b in range((-j)%4,21-i-j-k-a,4):
                c = 20-i-j-k-a-b
                assert (c+k)%4 == 0
                s |= plus(plus(A[a],B[b]),C[c])
                if s == F:
                    return F
        return opp(s)
    @lru_cache(None)
    def blocked(i,j,k,v):
        masks = (target(i+1,j,k),target(i,j+1,k),target(i,j,k+1))
        return sum(move(m,neg[v]) << (64*h) for h,m in enumerate(masks))
    counts = [1,0,0,0,0,0]
    def visit(avail,sub,path):
        while avail:
            u = avail & -avail
            t = u.bit_length()-1
            f,v = divmod(t,64)
            d = len(path)+1
            counts[d] += 1
            if d==5:
                return path+(t,)
            if counts[d]%8192==0 and time.monotonic()>deadline:
                raise Budget
            new = {(i+(f==0),j+(f==1),k+(f==2),add[w][v]) for i,j,k,w in sub}
            nxt = avail  # >=t, so another copy of this mark is permitted
            for state in new:
                nxt &= ~blocked(*state)
                if not nxt:
                    break
            if nxt:
                hit = visit(nxt,sub|new,path+(t,))
                if hit is not None:
                    return hit
            avail -= u
    init = (0,0,0,0)
    assert not (target(0,0,0)&1)
    hit = visit(((1<<192)-1) & ~blocked(*init),{init},())
    return counts,hit

hist = Counter()
for T,weight in reps:
    if time.monotonic()>deadline:
        print("budget exhausted before",T,flush=True)
        break
    try:
        counts,hit = marked(T)
    except Budget:
        print("budget exhausted within",T,flush=True)
        break
    print("bulk",T,"orbit",weight,"avoiding marked multisets by size",counts,flush=True)
    hist[max(d for d,n in enumerate(counts) if n)] += weight
    if hit is not None:
        print("CANDIDATE q=4, bulk cube masks",T,
              "bulk multiplicity 3, five marks (fiber,kernel)",
              [(t//64,coords(t%64)) for t in hit],flush=True)
        break
print("labelled bulk misses by greatest avoiding mark count (5 stops search)",dict(hist))
```
