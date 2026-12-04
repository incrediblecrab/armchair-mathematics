```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import time
import numpy as np

start = time.monotonic()
colors = range(4)
cap = lambda s: 15 if s.bit_count() >= 3 else s
masks = [s for s in range(1, 16) if cap(s) == s]
rows = [(a,b,u,v) for a,b in product(colors, repeat=2)
        for u in masks if u & (1 << b) for v in masks if v & (1 << a)]
perms = list(permutations(colors))
def perm_mask(s,p):
    return sum(1 << p[c] for c in colors if s & (1 << c))
def canon(r):
    a,b,u,v = r
    return min((p[a],p[b],perm_mask(u,p),perm_mask(v,p)) for p in perms)
reps = sorted(set(map(canon, rows)))
idx = {r: reps.index(canon(r)) for r in rows}
assert len(rows) == 400 and len(reps) == 27
def encode(rs):
    return sum(1 << k for k in {idx[r] for r in rs})
bare = encode((a,b,1<<b,1<<a) for a,b in product(colors,repeat=2))
ear = encode((a,b,(1<<b)|(1<<c),(1<<a)|(1<<c))
             for a,b,c in product(colors,repeat=3) if a != b)

# The two ends of the parent rim edge are the first and last vertex of
# a four-edge path. Fix the hub to color 0; include it in each path-end mask.
hm = [s for s in masks if s & 1]
assert len(hm) == 5
states = list(product(colors,hm))
@lru_cache(None)
def edge(t):
    e = np.zeros((20,20),dtype=np.uint8)
    for (a,b,u,v),k in idx.items():
        if t >> k & 1:
            e[5*a+hm.index(cap(u|1)),5*b+hm.index(cap(v|1))] = 1
    return e
good = np.array([[(l|r).bit_count() >= 3 for r in hm] for l in hm],np.uint8)

# Split the four slots into two consecutive pairs. Coordinates of an
# 80-bit join vector are (inner color of half-path, shared vertex state).
J = np.zeros((4,4,80,80),dtype=np.uint8)
for b,a,x,y,m in product(colors,repeat=5):
    if len({a,b,x,y,m}) >= 3:
        J[b,a,20*x+5*m:20*x+5*m+5,20*y+5*m:20*y+5*m+5] = good
J = np.repeat(J,5,axis=1)
def bits(a):
    return tuple(int.from_bytes(v.tobytes(),"little") for v in
                 np.packbits(a.reshape(-1,80),axis=1,bitorder="little"))
@lru_cache(None)
def half(t,u):
    E,F = edge(t),edge(u)
    H = np.stack([(E[:,5*x:5*x+5] @ good @ F[5*x:5*x+5,:]) != 0
                  for x in colors],axis=1)  # first state, inner color, last state
    L = ((H.reshape(1,20,1,80).astype(np.uint8) @ J) != 0)
    return bits(L), bits(H.transpose(2,1,0))

groups = [[] for _ in reps]
for i,(a,u) in enumerate(states):
    for j,(b,v) in enumerate(states):
        k = idx[a,b,cap(u|(1<<b)),cap(v|(1<<a))]
        groups[k].append((20*b+i,j))
def wheel(L,R):
    z = 0
    for k,g in enumerate(groups):
        for i,j in g:
            if L[i] & R[j]:
                z |= 1 << k
                break
    return z
@lru_cache(None)
def closes(t,u):
    return any(t>>idx[a,b,m,n]&1 and u>>idx[a,b,p,q]&1
               and (m|p).bit_count() >= 3 and (n|q).bit_count() >= 3
               for a,b,m,n in rows if a==0 and b<=1
               for p in masks if p&(1<<b) for q in masks if q&(1<<a))

# An independent enumeration, without mask compression, checks the base
# wheel relation and counts monochromatic rim edges of its valid colorings.
direct = set()
mono = Counter()
for rim in product(colors,repeat=5):
    if len(set(rim)) < 3:
        continue
    for h in colors:
        seen = [{rim[(i-1)%5],rim[(i+1)%5],h} for i in range(5)]
        if all(len(seen[i])>=3 for i in (1,2,3)):
            direct.add((rim[0],rim[4],
                        cap(sum(1<<c for c in seen[0])),
                        cap(sum(1<<c for c in seen[4]))))
            if min(map(len,seen))>=3:
                mono[sum(rim[i]==rim[(i+1)%5] for i in range(5))] += 1
assert encode(direct) == wheel(half(bare,bare)[0],half(bare,bare)[1])
print("rows",len(rows),len(reps),"bare/ear",hex(bare),hex(ear),
      "isolated wheel valid labeled colorings by monochromatic rim edges",dict(mono),flush=True)

tables = {bare:"edge",ear:"ear"}
done = {}
round_no = 0
while True:
    ts = list(tables)
    left,right = {},{}
    for t,u in product(ts,repeat=2):
        l,r = half(t,u)
        left.setdefault(l,(t,u))
        right.setdefault(r,(t,u))
    print("wheel round",round_no,"input tables",len(ts),
          "distinct left/right half signatures",len(left),len(right),flush=True)
    for l,lt in left.items():
        for r,rt in right.items():
            key = (lt,rt)
            if key not in done:
                t = wheel(l,r)
                done[key] = t
                tables.setdefault(t,lt+rt)
        if time.monotonic()-start > 245:
            break
    if len(tables)==len(ts) and len(done)>=len(left)*len(right):
        print("WHEEL FIXED POINT",len(tables),"ordered 4-slot words",len(ts)**4)
        break
    print("tables so far",len(tables),"sizes",dict(Counter(t.bit_count() for t in tables)),flush=True)
    if time.monotonic()-start>245:
        print("wheel closure incomplete")
        break
    round_no+=1
wts = sorted(set(done.values()))
bad = [(t,u) for t in wts for u in tables if not closes(t,u)]
print("wheel outputs",len(wts),"closing pairs tested",len(wts)*len(tables),"rejects",len(bad))
print("whole tables hex and first derivation (four child tables in path order):")
for t,w in list(tables.items())[:150]:
    print(hex(t),w if isinstance(w,str) else ' '.join(map(hex,w)))
if bad:
    print("REJECTING ROOT (wheel-table, fifth child)",[(hex(t),hex(u)) for t,u in bad[:5]])
```
