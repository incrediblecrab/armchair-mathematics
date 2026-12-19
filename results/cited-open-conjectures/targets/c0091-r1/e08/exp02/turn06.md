```python
import itertools as it
import time, zlib
from collections import Counter, deque
import numpy as np

# Summarize arbitrary consecutive runs supported on THREE out of the six
# tracks. The other three wires pass through unchanged. Store the exact
# input/output four-colour relation, not separate colour orbits at each end.
# By permuting tracks, take the first rung to be (0,1).
D = tuple((a,b) for a in range(4) for b in range(4) if a!=b)
di = {d:i for i,d in enumerate(D)}
states = tuple(it.product(range(12),repeat=3))
at = {s:i for i,s in enumerate(states)}
pairs = ((0,1),(0,2),(1,2))
pal = tuple(it.permutations(range(4)))
cm = [[di[p[a],p[b]] for a,b in D] for p in pal]
def canon(s):
    return min(tuple(m[d] for d in s) for m in cm)
reps = sorted({canon(s) for s in states if D[s[0]][1]!=D[s[1]][1]})
K = len(reps)
assert 0<K<=64
# Bit i means this output is reachable from the literal input reps[i].
# All other possible inputs are obtained by SIMULTANEOUS palette permutations.
zero = np.zeros(1729,np.uint64)
for i,s in enumerate(reps):
    zero[at[s]] = 1<<i
back = []
for i,j in pairs:
    pred = np.full((4,1729),1728,np.int32)
    for v,s in enumerate(states):
        b,x = D[s[i]]
        d,y = D[s[j]]
        if b==d:
            continue
        us = [a for a in range(4) if a!=b and len({a,d,x})==2]
        vs = [c for c in range(4) if c!=d and len({c,b,y})==2]
        assert len(us)==len(vs)==2
        for h,(a,c) in enumerate(it.product(us,vs)):
            t = list(s)
            t[i],t[j]=di[a,b],di[c,d]
            pred[h,v]=at[tuple(t)]
    back.append(pred)

def step(t,h):
    m = back[h]
    return t[m[0]]|t[m[1]]|t[m[2]]|t[m[3]]

def pack(t):
    return zlib.compress(t.tobytes(),1)
def unpack(b):
    return np.frombuffer(zlib.decompress(b),np.uint64)

root = step(zero,0)
assert root[-1]==0
start = time.monotonic()
B = pack(root)
seen = {B:0}
queue = deque([(B,1)])
depths = Counter({1:1})
parents = [(-1,0)]
arcs = Counter()
# An absorbing envelope: only the first input cross-edge and the last
# output cross-edge constrain the three tracks. Check exact equality.
top = (1<<K)-1
tops = []
for i,j in pairs:
    t = np.zeros_like(zero)
    for v,s in enumerate(states):
        if D[s[i]][0]!=D[s[j]][0]:
            t[v]=top
    tops.append(pack(t))
for h,b in enumerate(tops):
    for j in range(3):
        assert pack(step(unpack(b),j))==tops[j]

while queue and len(seen)<150000 and time.monotonic()-start<180:
    b,d = queue.popleft()
    t = unpack(b)
    u = seen[b]
    for h in range(3):
        w = pack(step(t,h))
        if w not in seen:
            seen[w]=len(seen)
            queue.append((w,d+1))
            parents.append((u,h))
            depths[d+1]+=1
        arcs['tested']+=1
        if w in tops:
            arcs['to-envelope']+=1
print("admissible input orbits",K,"exact normalized transfer relations",len(seen),
      "pending",len(queue),"arcs",dict(arcs),"shortest representative lengths",sorted(depths.items()),flush=True)
def word(v):
    a = []
    while v>=0:
        v,h = parents[v]
        a.append(h)
    return tuple(reversed(a))
for h,b in enumerate(tops):
    print("first->last",pairs[0],pairs[h],"unconstrained-envelope shortest word",
          tuple(pairs[j] for j in word(seen[b])) if b in seen else None,flush=True)
if not queue:
    longest = len(parents)-1
    print("one longest representative",tuple(pairs[j] for j in word(longest)),flush=True)

# Independent exact action check, with an explicit output-side expansion.
for ws in ((0,), (0,1), (0,2,1,1,0), (0,0,1,2,0,2,1)):
    t = zero
    for h in ws:
        t = step(t,h)
    for k in (0,K//2,K-1):
        possible = {reps[k]}
        for h in ws:
            i,j = pairs[h]
            nxt = set()
            for s in possible:
                a,b = D[s[i]]
                c,d = D[s[j]]
                if b==d:
                    continue
                for x,y in it.product(range(4),repeat=2):
                    if x==b or y==d or len({a,d,x})!=2 or len({c,b,y})!=2:
                        continue
                    u = list(s)
                    u[i],u[j]=di[b,x],di[d,y]
                    nxt.add(tuple(u))
            possible=nxt
        assert possible=={s for v,s in enumerate(states) if int(t[v])&(1<<k)}
print("forward/backward relation checks passed")
```
