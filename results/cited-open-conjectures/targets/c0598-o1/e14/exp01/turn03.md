```python
from itertools import combinations, permutations
from collections import Counter

edges = list(combinations(range(4, 9), 2))
index = {p:i for i,p in enumerate(edges)}
R = 496

def vs(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def seed(a,b,c):
    masks = [4]*a + [8]*b + [12]*(5-a-b)
    A = [15 ^ (1<<i) for i in range(4)] + masks
    for i,m in enumerate(masks,4):
        for j in vs(m):
            A[j] |= 1<<i
    for k,(i,j) in enumerate(edges):
        if c >> k & 1:
            A[i] |= 1<<j
            A[j] |= 1<<i
    return tuple(A)

def add(A,m):
    return tuple(a | (((m>>i)&1)<<len(A)) for i,a in enumerate(A)) + (m,)

def p6(A):
    def dfs(x,avail,n):
        nxt = avail & A[x]
        if n == 5:
            return bool(nxt)
        rem = avail & ~A[x]
        return any(dfs(y,rem,n+1) for y in vs(nxt))
    return any(dfs(i,((1<<len(A))-1)^(1<<i),1) for i in range(len(A)))

def orbits(a,b):
    masks = [4]*a + [8]*b + [12]*(5-a-b)
    maps = []
    for p in permutations(range(5)):
        image = [masks[j] for j in p]
        if image != masks and image != [{4:8,8:4,12:12}[m] for m in masks]:
            continue
        maps.append([index[tuple(sorted((4+p[i-4],4+p[j-4])))] for i,j in edges])
    unseen = set(range(1024))
    while unseen:
        c = min(unseen)
        unseen.difference_update(sum(1<<p[k] for k in vs(c)) for p in maps)
        yield c

def check(A,certificate=False):
    N = [a|(1<<i) for i,a in enumerate(A)]
    assert ((1<<len(A))-1) & ~(N[0]|N[1]) == R
    W = [R & ~m for m in N]
    history = [sum(m.bit_count() for m in W)]
    while True:
        spread = []
        for m in W:
            s = 0
            for r in vs(m):
                s |= N[r] & R
            spread.append(s)
        new = W.copy()
        for x,n in enumerate(N):
            for y in vs(n):
                new[x] &= spread[y]
        if new == W:
            break
        W = new
        history.append(sum(m.bit_count() for m in W))
    D = [0]*4
    bad = []
    for r in range(4,len(A)):
        mark = A[r]&15
        if mark.bit_count() != 1:
            continue
        for y in range(len(A)):
            choices = N[y] & (15 ^ mark)
            if choices and not (N[r]&W[y]):
                bad.append((r,next(vs(choices)),y,tuple(vs(W[y]))))
                break
        else:
            D[mark.bit_length()-1] |= 1<<r
    while True:
        old = D[:]
        for j in range(4):
            for r in vs(old[j]):
                if any(i != j and not (A[r]&old[i]) for i in (2,3)):
                    D[j] ^= 1<<r
        if D == old:
            break
    if certificate:
        return history,bad,[tuple(vs(m)) for m in D]
    return D[2] and D[3] and all(D[(A[r]&15).bit_length()-1] & (1<<r)
                                 for r in range(9,len(A)))

print("Three ten-vertex branches: (seed, witness mask, parked state counts,"
      " direct obstructions (robber, departing mark, destination, fixed-point fiber),"
      " remaining marked domains)")
for c in (413,427):
    A = seed(2,2,c)
    for h in range(32):
        m = 1 | (h<<4)
        if not m&16 or m&32 or (m&192).bit_count()!=1:
            continue
        B = add(A,m)
        if not p6(B):
            print(c,m,*check(B,True))

# Independently audit all 5-vertex territories, without the prior paw,
# doubleton, matching, or mask-coverage exclusions. Some vertex in each
# residual private cell is necessary already for a safe marked opening.
print("Shape (|P2|,|P3|,|P23|): orbits, P6-free, viable without witness,"
      " P6-free 0-private attachments meeting both private cells,"
      " viable attachments, base orbits with a viable attachment")
for a in (1,2):
    for b in range(a,6-a):
        C = Counter()
        for c in orbits(a,b):
            C["orbits"] += 1
            A = seed(a,b,c)
            if p6(A):
                continue
            C["free"] += 1
            if not check(A):
                continue
            C["base"] += 1
            L = ((1<<a)-1)<<4
            H = ((1<<b)-1)<<(4+a)
            any_live = False
            for h in range(32):
                m = 1 | (h<<4)
                if not m&L or not m&H:
                    continue
                B = add(A,m)
                if p6(B):
                    continue
                C["ext"] += 1
                if check(B):
                    C["live"] += 1
                    any_live = True
            C["some"] += any_live
        print((a,b,5-a-b),*(C[k] for k in ("orbits","free","base","ext","live","some")),flush=True)
```
