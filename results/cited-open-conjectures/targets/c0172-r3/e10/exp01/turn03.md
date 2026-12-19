```python
from itertools import permutations
from collections import Counter
import numpy as np

# Polygon blocks (or bridges) sharing one cut vertex h, with arbitrary
# triangulations inside the polygons. Pin only h=0, by color symmetry.
# A walks to a new core vertex; C returns to h; B advances on the rim.
# A lobe is A(A|B)*C with >=1 B between departure and return: otherwise
# the rung from h to the same rim vertex is repeated. B's at h are free.
bit = [1 << x for x in range(4)]
cap = lambda x: 15 if x.bit_count() >= 3 else x
S = [(a,b,m,n) for a in range(4) for b in range(4)
     for m in range(1,16) if cap(m)==m and m&bit[b]
     for n in range(1,16) if cap(n)==n and n&bit[a]]
idx = {s:i for i,s in enumerate(S)}
pred = {op:[[] for _ in S] for op in "ABCF"}
for i,(a,b,m,n) in enumerate(S):
    for x in range(4):
        dest = idx[x,b,bit[a]|bit[b],cap(n|bit[x])]
        if cap(m|bit[x]) == 15:
            pred["A"][dest].append(i)
            if x == 0:
                pred["C"][dest].append(i)
        if a == 0:
            pred["F"][dest].append(i)  # departure from h, no local demand
        if cap(n|bit[x]) == 15:
            pred["B"][idx[a,x,cap(m|bit[x]),bit[a]|bit[b]]].append(i)

# At the first departure only, insist h already sees three in that
# occurrence. All later departures waive its demand. No diagonal is used.
P = [(0,)+p for p in permutations((1,2,3))]
def canon(s):
    a,b,m,n = s
    def mask(t,p):
        return sum(bit[p[j]] for j in range(4) if t&bit[j])
    return min((p[a],p[b],mask(m,p),mask(n,p)) for p in P)
starts = sorted({canon(S[i]) for i,v in enumerate(pred["C"]) if v})
assert len(starts) <= 64
dt = next(t for k,t in [(8,np.uint8),(16,np.uint16),(32,np.uint32),(64,np.uint64)]
          if len(starts)<=k)
cut = np.array([idx[s] for s in starts])
flags = np.array([1<<j for j in range(len(starts))],dt)
origin = np.zeros(len(S),dt)
origin[cut] = flags
arcs = {}
for op,pr in pred.items():
    dest = [i for i,ls in enumerate(pr) if ls]
    arcs[op] = (dest,np.array([j for i in dest for j in pr[i]]),
                np.cumsum([0]+[len(pr[i]) for i in dest[:-1]]))
bufs = [origin.tobytes()]
ids = {bufs[0]:0}
acc = [True]
trans = {}
def step(i,op):
    if (i,op) not in trans:
        ds,src,off = arcs[op]
        out = np.zeros(len(S),dt)
        out[ds] = np.bitwise_or.reduceat(np.frombuffer(bufs[i],dt)[src],off)
        b = out.tobytes()
        if b not in ids:
            ids[b]=len(bufs)
            bufs.append(b)
            acc.append(bool((out[cut]&flags).any()))
        trans[i,op]=ids[b]
    return trans[i,op]

# Grammar phases: 0=at h, 1=in lobe before first B, 2=after first B.
# Keep the number of returns capped at 2 and the rim length capped at 3.
start = (0,0,0,0)
front = {start:""}
seen = {start}
bad = Counter()
examples = []
print("cut-state orbits",len(starts))
for length in range(101):
    nxt = {}
    for (i,phase,returns,r),w in front.items():
        choices = [("B","B",0 if phase==0 else 2,returns,min(3,r+1)),
                   ("A","F" if phase==0 and returns else "A",
                    1 if phase==0 else phase,returns,r)]
        if phase==2:
            choices.append(("C","C",0,min(2,returns+1),r))
        for letter,op,p,k,t in choices:
            j=step(i,op)
            if letter=="C" and k==2 and t==3 and not acc[j]:
                bad[length+1]+=1
                if len(examples)<10:
                    examples.append(w+letter)
            key=(j,p,k,t)
            if key not in seen:
                seen.add(key)
                nxt[key]=w+letter
    if length<10 or length%5==0 or not nxt:
        print("length",length,"front",len(front),"profiles",len(bufs),
              "failed tests",sum(bad.values()),flush=True)
    if not nxt or len(bufs)>30000 or len(seen)>120000 or examples:
        print("closure complete",not nxt,"grammar/profile states",len(seen),
              "first stronger-test failures",examples)
        break
    front=nxt
```
