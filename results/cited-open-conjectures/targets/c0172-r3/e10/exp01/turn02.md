```python
from itertools import permutations
from collections import Counter
import numpy as np

# Every triangulated polygon core contains its boundary cycle. First test
# the exact neighborhood demands using just that cycle and the collar.
# A failure here requires a retest WITH the core diagonals.
P = list(permutations(range(4)))
bit = [1 << x for x in range(4)]
cap = lambda m: 15 if m.bit_count() >= 3 else m
S = [(a,b,m,n) for a in range(4) for b in range(4)
     for m in range(1,16) if cap(m)==m and m&bit[b]
     for n in range(1,16) if cap(n)==n and n&bit[a]]
idx = {s:i for i,s in enumerate(S)}
def rename(s,p):
    a,b,m,n = s
    def mask(t):
        return sum(bit[p[i]] for i in range(4) if t&bit[i])
    return p[a],p[b],mask(m),mask(n)

# At a rung, a,b are the current core/rim colors. m,n are colors
# supplied so far by ORIGINAL neighbors of the two active vertices.
# Letter A retires the core vertex, B the rim vertex.
pred = [[[] for _ in S] for d in range(2)]
for i,(a,b,m,n) in enumerate(S):
    for x in range(4):
        if cap(m|bit[x]) == 15:
            pred[0][idx[x,b,bit[a]|bit[b],cap(n|bit[x])]].append(i)
        if cap(n|bit[x]) == 15:
            pred[1][idx[a,x,cap(m|bit[x]),bit[a]|bit[b]]].append(i)
lastB = [s for i,s in enumerate(S) if pred[1][i]]
starts = sorted({min(rename(s,p) for p in P) for s in lastB})
print("rung states, cut-state color orbits:",len(S),len(starts))
assert len(starts) <= 64
dt = np.uint64 if len(starts)>32 else np.uint32 if len(starts)>16 else np.uint16
cut = np.array([idx[s] for s in starts])
flags = np.array([1<<j for j in range(len(starts))], dtype=dt)
origin = np.zeros(len(S),dt)
origin[cut] = flags
arcs = []
for pr in pred:
    dest = [i for i,ls in enumerate(pr) if ls]
    offsets = np.cumsum([0]+[len(pr[i]) for i in dest[:-1]])
    arcs.append((np.array(dest),np.array([j for i in dest for j in pr[i]]),offsets))
def advance(buf,d):
    dest,source,offsets = arcs[d]
    out = np.zeros(len(S),dt)
    out[dest] = np.bitwise_or.reduceat(np.frombuffer(buf,dt)[source],offsets)
    return out.tobytes()
def closes(buf):
    return bool((np.frombuffer(buf,dt)[cut]&flags).any())

# Determinize the transfer relation, preserving each possible cut state
# separately (returning merely up to a color permutation would be unsound).
bufs = [origin.tobytes()]
ids = {bufs[0]:0}
trans = {}
acc = [closes(bufs[0])]
def step(i,d):
    if (i,d) not in trans:
        b = advance(bufs[i],d)
        if b not in ids:
            ids[b]=len(bufs)
            bufs.append(b)
            acc.append(closes(b))
        trans[i,d] = ids[b]
    return trans[i,d]

# A cyclic word cut at B|A gives a simple collar for >=3 letters
# of each kind and at least two runs of each kind.
s0 = (step(0,0),1,0,0,0)
front = {s0:"A"}
seen = {s0}
fail = []
badstates = 0
for L in range(1,101):
    nxt = {}
    for (i,k,r,changes,last),w in front.items():
        if k==r==3 and changes==3 and last==1 and not acc[i]:
            badstates += 1
            if len(fail)<12: fail.append(w)
        for d in (0,1):
            t = (step(i,d),min(3,k+(d==0)),min(3,r+(d==1)),
                 min(3,changes+(d!=last)),d)
            if t not in seen:
                seen.add(t)
                nxt[t] = w+"AB"[d]
    if L<=12 or L%5==0 or not nxt:
        print("length",L,"new states",len(front),"total transfer profiles",len(bufs),
              "bad accepting-cut tests",badstates,flush=True)
    if not nxt or len(bufs)>30000 or len(seen)>120000:
        print("closure complete:",not nxt,"first annulus-only failures:",fail)
        break
    front = nxt
```

