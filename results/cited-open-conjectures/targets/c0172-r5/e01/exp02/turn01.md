```python
from itertools import product
from functools import lru_cache
from collections import deque
from time import monotonic

# Sector i has corners A_i,A_{i+1},B_{i+1},B_i. Its diagonal
# ends at B_i for l/L, at B_{i+1} for r/R. Uppercase adds a
# degree-three guard in the triangle containing both inner vertices.
letters = "lrLR"
states = [(a,b,c,d) for a,b,c,d in product(range(1,4),range(4),range(1,4),range(4))
          if a != c]
index = {x:i for i,x in enumerate(states)}
# The other 48 of the nominal 144 pair states have equal inner colors.
# Every closed walk can be renamed to start with inner colors (1,2).
starts = [i for i,(a,b,c,d) in enumerate(states) if (a,c)==(1,2)]
identity = tuple(1 << i for i in starts)

def make_step(left, right):
    # 0 = no diagonal ending here, 1 = unguarded, 2 = guarded.
    rows = []
    for a,b,c,d in states:
        mask = 0
        for e,f in product(range(1,4),range(4)):
            if c == e:
                continue
            if left == 2 or right == 2:
                ok = not ((left == 2 and d in (a,c)) or
                          (right == 2 and d in (c,e)))
            else:
                seen = {b,c,f}
                if left: seen.add(a)
                if right: seen.add(e)
                ok = len(seen) >= 3
            if ok:
                mask |= 1 << index[c,d,e,f]
        rows.append(mask)
    tables = []
    for k in range(0,len(rows),8):
        tab = [0]*256
        for x in range(1,256):
            bit = x & -x
            tab[x] = tab[x ^ bit] | rows[k + bit.bit_length()-1]
        tables.append(tab)

    @lru_cache(maxsize=32768)
    def advance(mask):
        result = 0
        for tab in tables:
            result |= tab[mask & 255]
            mask >>= 8
        return result
    return advance

maps = {(a,b):make_step(a,b) for a,b in product(range(3),repeat=2)}
T = {(s,t):maps[{"r":1,"R":2}.get(s,0), {"l":1,"L":2}.get(t,0)]
     for s,t in product(letters,repeat=2)}

def step(p,s,t):
    f = T[s,t]
    return tuple(map(f,p))

def diagonal(p):
    return sum(bool(m & bit) for m,bit in zip(p,identity))

def bounded():
    for n in range(4,9):
        hist = [0]*17
        for chars in product(letters,repeat=n):
            p, s = identity, chars[-1]
            for t in chars:
                p, s = step(p,s,t), t
            h = diagonal(p)
            hist[h] += 1
            if not h:
                print("ZERO DIAGONAL:", "".join(chars), flush=True)
                return False
        print("n", n, "normalized diagonal support : number of labeled words",
              {i:v for i,v in enumerate(hist) if v}, flush=True)
    return True

def subset(p,q):
    return all((a & b)==a for a,b in zip(p,q))

def closure(first):
    # Each stored profile is an actual length >=4 path. Dropping any
    # rowwise superset is sound: Boolean right multiplication is monotone.
    keep = {t:{} for t in letters}
    queue = deque()
    def insert(t,p,w):
        k = keep[t]
        if p in k or any(subset(q,p) for q in k):
            return
        for q in [q for q in k if subset(p,q)]:
            del k[q]
        k[p] = w
        queue.append((t,p))
    seeds = []
    for chars in product(letters,repeat=4):
        p,s = identity,first
        for t in chars:
            p,s = step(p,s,t),t
        seeds.append((s,p))
        insert(s,p,"".join(chars))
    begin = monotonic()
    expanded = 0
    while queue:
        s,p = queue.popleft()
        if p not in keep[s]:
            continue
        w = keep[s][p]
        if s==first and diagonal(p)==0:
            print("ZERO DIAGONAL:", w, flush=True)
            return False
        for t in letters:
            insert(t,step(p,s,t),w+t)
        expanded += 1
        if expanded % 50 == 0 and monotonic()-begin > 40:
            print("closure incomplete", first, "expanded", expanded,
                  "retained", [len(keep[t]) for t in letters], flush=True)
            return True

    def covered(t,p):
        return any(subset(q,p) for q in keep[t])
    assert all(covered(s,p) for s,p in seeds)
    assert all(covered(t,step(p,s,t)) for s in letters for p in keep[s] for t in letters)
    print("verified inductive closure", first, "retained by last letter",
          [len(keep[t]) for t in letters], "minimum normalized diagonal",
          min(map(diagonal,keep[first])), "expanded", expanded, flush=True)
    return True

if bounded():
    for first in letters:
        if not closure(first):
            break
```
