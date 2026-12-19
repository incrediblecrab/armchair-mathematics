```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def bm(vs):
    return sum(1 << v for v in set(vs))

@lru_cache(maxsize=4096)
def N(G):
    out = [(1<<i)|a for i,a in enumerate(G)]
    for i,a in enumerate(G):
        for j in bits(a):
            out[j] |= 1<<i
    return tuple(out)

# Encode all induced P6 patterns on four old and two new labels.
bad = {}
for P in permutations(range(6)):
    if P[0] > P[-1]:
        continue
    E = {tuple(sorted(ab)) for ab in zip(P,P[1:])}
    h = sum(1<<(j*(j-1)//2+i) for i,j in E if j<4)
    a,b = (bm(i for i in range(4) if (i,j) in E) for j in (4,5))
    bad.setdefault((h,a,int((4,5) in E)),set()).add(b)

@lru_cache(None)
def col(n,i):
    block = (1 << (1<<i))-1
    return (((1 << (1<<n))-1)//((1 << (2<<i))-1)) * (block << (1<<i))

@lru_cache(maxsize=32000)
def cube(n,on,off):
    a = (1 << (1<<n))-1
    for i in bits(on):
        a &= col(n,i)
    for i in bits(off):
        a &= ~col(n,i)
    return a

@lru_cache(None)
def quads(n):
    return [(f,bm(f),tuple(bm(f[j] for j in bits(i)) for i in range(16)))
            for f in combinations(range(n),4)]

def proj(m,f):
    return sum(((m>>v)&1)<<i for i,v in enumerate(f))

@lru_cache(maxsize=1024)
def layers(G):
    for_return = []
    n = len(G)
    for f,s,sub in quads(n):
        h = sum(((G[b]>>a)&1)<<(j*(j-1)//2+i)
                for j,b in enumerate(f) for i,a in enumerate(f[:j]))
        if any((h,a,1) in bad or (h,a,0) in bad for a in range(16)):
            for_return.append((f,h,tuple(cube(n,u,s^u) for u in sub)))
    return for_return

@lru_cache(maxsize=2000)
def good(G):
    if not G:
        return 1
    H,m = G[:-1],G[-1]
    z = [good(H)]*2
    for f,h,cs in layers(H):
        a = proj(m,f)
        for e in (0,1):
            for b in bad.get((h,a,e),()):
                z[e] &= ~cs[b]
    return z[0] | (z[1] << (1<<len(H)))

def replies(G,D,r):
    n = len(G)
    Z = N(G)
    for s in bits(Z[r] & ~(Z[D[0]]|Z[D[1]]|Z[D[2]])):
        yield G,s
    for m in bits(good(G) & cube(n,1<<r,bm(D))):
        yield G+(m,),n

# Exact fixed point for a relaxation: cops occupy named vertices only.
# An unnamed robber is represented by its FULL mask on the named graph.
# A move between different masks requires a P6-free adjacent pair
# realization, not just two individually valid masks. All passes allowed.
@lru_cache(maxsize=256)
def relax(G):
    n = len(G)
    Z = N(G)
    masks = list(bits(good(G)))
    M = len(masks)
    A = list(Z) + [m|(1<<(n+i)) for i,m in enumerate(masks)]
    for i,m in enumerate(masks):
        for j in bits(m):
            A[j] |= 1<<(n+i)
    bans = [0]*M
    for f,h,cs in layers(G):
        classes = [0]*16
        groups = [[] for _ in range(16)]
        for i,m in enumerate(masks):
            j = proj(m,f)
            classes[j] |= 1<<i
            groups[j].append(i)
        for a,is_ in enumerate(groups):
            denied = 0
            for b in bad.get((h,a,1),()):
                denied |= classes[b]
            if denied:
                for i in is_:
                    bans[i] |= denied
    for i,B in enumerate(bans):
        A[n+i] |= (((1<<M)-1) ^ B)<<n
    rows = list(combinations_with_replacement(range(n),3))
    idx = {c:i for i,c in enumerate(rows)}
    W = [((1<<(n+M))-1) & ~(A[a]|A[b]|A[c]) for a,b,c in rows]
    ds = [tuple({idx[tuple(sorted(d))] for d in product(*(bits(Z[c]) for c in C))})
          for C in rows]
    # Store only named-robber entries of each full round for reporting.
    history = []
    while True:
        history.append(tuple(w & ((1<<n)-1) for w in W))
        unique = {}
        for w in set(W):
            R = 0
            for j in bits(w):
                R |= A[j]
            unique[w] = R
        reach = [unique[w] for w in W]
        new = W.copy()
        for i,targets in enumerate(ds):
            for j in targets:
                new[i] &= reach[j]
                if not new[i]:
                    break
        if new == W:
            break
        W = new
    return idx,history

G0 = (0,1,2,4,8,17)
assert [m for m in bits(good(G0)) if m&32 and not m&7] == [40,56]
def state(C,r):
    return tuple(sorted(C)),r
def assess(G,req):
    idx,hist = relax(G)
    for h,W in enumerate(hist):
        if any(not (W[idx[C]]>>r)&1 for C,r in req):
            return h
    return -1

start = monotonic()
front = [(G0,tuple(range(6)),(state((1,2,3),5),))]
for depth in (1,2,3):
    new = []
    tested = parents = 0
    before, after = Counter(), Counter()
    for G,F,req in front:
        if monotonic()-start > 85:
            break
        parents += 1
        p,x,v,y,q,r = F
        rot,other = (p,x,v),(p,x,y)
        for H,s in replies(G,rot,r):
            for J,t in replies(H,other,r):
                tested += 1
                F2 = (r,p,x,v,y,s)
                req2 = req+(state(rot,s),state(other,t))
                h = assess(J,req2)
                before[h] += 1
                if h == -1:
                    new.append((J,F2,req2))
    print("depth",depth,"parents",parents,"of",len(front),"joint",tested,
          "first failed abstract deletion (-1=fixed-point survival)",dict(sorted(before.items())),
          "seconds",round(monotonic()-start,1),flush=True)
    if parents<len(front) or not new or depth==2:
        break
    front = new

# Name the pincer reply jointly as well, at both ends of a full
# first rotation. Recheck all roots AND alternative successor states.
ct = Counter()
example = {}
done = 0
for H,s in replies(G0,(0,1,2),5):
    for J,t in replies(H,(0,1,3),5):
        if monotonic()-start > 190:
            break
        done += 1
        for K,u in replies(J,(0,2,4),5):
            for L,w in replies(K,(5,1,3),s):
                req = (state((1,2,3),5), state((0,1,2),s), state((0,1,3),t),
                       state((0,2,4),u), state((5,1,3),w))
                rank = assess(L,req)
                ct[rank] += 1
                if rank == -1 and len(L) not in example:
                    example[len(L)] = L, (s,t,u,w)
print("joint histories with both pincers: completed relay pairs",done,"of 8",
      "ranks",dict(sorted(ct.items())),"surviving examples",example,flush=True)
```
