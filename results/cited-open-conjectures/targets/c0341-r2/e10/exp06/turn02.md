```python
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations
import numpy as np

# Test all chain lengths by closing the reachable normalized DP states.
# x,y are the two chord permutations read outwards from the central cap.
P = [(0,1,2), (1,0,2), (0,2,1), (2,1,0), (1,2,0), (2,0,1)]
inv = [0,1,2,3,5,4]
dist = [0,1,1,1,2,2]  # minimum transpositions to identity
img = np.array([[sum(1 << p[s] for s in range(3) if m >> s & 1)
                 for m in range(8)] for p in P])
M = np.arange(64)
A, B = M % 8, M // 8
pc = np.array([m.bit_count() for m in range(64)], dtype=np.int32)
high = [M[(M & (1 << b)) != 0] for b in range(6)]
idx = {(x,y): (7 ^ (A | img[inv[y],B])) + 8*(7 ^ (img[x,A] | B))
       for x in range(6) for y in range(6)}
join = A + 8*(7 ^ B)

def subset(d, bits):
    z = d.copy()
    for b in bits:
        h = high[b]
        z[h] = np.maximum(z[h], z[h ^ (1 << b)])
    return z

def initial(p):
    return (pc[M] + 3 - pc[img[p,A] & B] - 6).tobytes()

@lru_cache(maxsize=16384)
def step(data, x, y):
    # Before square i, D is the exact boundary-conditioned optimum
    # minus 3(i+1). E adds the square without changing that offset.
    d = np.frombuffer(data, dtype=np.int32)
    assert d.shape == (64,) and -1000 < int(d.min()) <= int(d.max()) < 1000
    e = pc[M] + subset(d, range(6))[idx[x,y]]
    # Option 1: close with the three 3-edge cap paths, then subtract 3(i+2).
    delta = int((e - pc[A & B]).max())
    # Option 2: add the join to the next square and advance the offset by 3.
    nxt = pc[B] + subset(e, range(3,6))[join] - 3
    return delta, int(nxt.max()), nxt.tobytes()

# Cross-check the center-out convention against the previous exhaustive run.
for t, expected in [(2,{1:2,2:52,3:6}), (3,{1:3,2:183,3:94}),
                    (4,{1:4,2:393,3:408,4:35})]:
    hist = Counter()
    for a,b,c,d in combinations(range(2*t+2),4):
        for x,y,z in [(1,0,2),(1,4,1),(1,4,2),(1,4,3)]:
            lab = [0]*(2*t+2)
            lab[a:d] = [x]*(b-a) + [y]*(c-b) + [z]*(d-c)
            data = initial(lab[t])
            for i in range(1,t+1):
                delta, _, data = step(data,lab[t-i],lab[t+i])
            hist[delta] += 1
    assert hist == expected, (t,hist)
print("center-out histogram cross-check passed", flush=True)

# The identity-labeled primal tree puts all monodromy in the chord
# labels and central cap label. Track their joint orbit partition:
# 0 = discrete, 1..3 = the corresponding transposition, 4 = transitive.
def merge(g,p):
    if p == 0 or p == g:
        return g
    if g == 0:
        return min(p,4)
    return 4

options = [[(q,int(p != q)) for q in range(6)
            if p == q or (dist[p]-dist[q]) % 2] for p in range(6)]
queue = deque()
parent = {}
for p in (0,1,4):  # all central labels up to global conjugacy
    key = (p,p,0,merge(0,p),False,initial(p))
    queue.append((key,0))
    parent[key] = None

depths, closes = Counter(), Counter()
pruned = repeats = zeros = 0
witnesses = []
while queue:
    key, depth = queue.popleft()
    x,y,b,g,nonempty,data = key
    depths[depth] += 1
    assert np.frombuffer(data,dtype=np.int32).max() == 0
    for X,dx in options[x]:
        for Y,dy in options[y]:
            used = b+dx+dy
            if used+dist[X]+dist[Y] > 4:
                continue
            G = merge(merge(g,X),Y)
            delta, gain, nxt = step(data,X,Y)
            if (nonempty and G == 4 and max(dist[X],dist[Y]) <= 1
                    and used+dist[X]+dist[Y] == 4):
                assert delta >= 0
                closes[delta] += 1
                if delta == 0:
                    zeros += 1
                    if len(witnesses) < 3:
                        word, k = [(X,Y)], key
                        while k is not None:
                            word.append(k[:2])
                            k = parent[k]
                        witnesses.append(word[::-1])
            # For any r>=1 future squares, keep an optimum partial set,
            # choose no new square vertices, take the three vertices of
            # every future join, and take one interior vertex per outer
            # cap path. This adds 3r, so a positive normalized gain
            # cannot be lost at ANY later termination.
            assert gain >= 0
            if gain > 0:
                pruned += 1
                continue
            k = (X,Y,used,G,True,nxt)
            if k in parent:
                repeats += 1
            else:
                parent[k] = key
                queue.append((k,depth+1))
print("closed state count",len(parent),"by shortest depth",dict(sorted(depths.items())))
print("positive-gain continuations pruned",pruned,"already-seen continuations",repeats)
print("eligible terminal transitions by exact delta",dict(sorted(closes.items())))
print("zero terminal transitions for any t>=2:",zeros,"witness words:",witnesses)
```
