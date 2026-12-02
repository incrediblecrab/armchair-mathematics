```python
from itertools import permutations
from collections import Counter
import numpy as np

def cells(n, x):
    ts = [t for t in range(1 << n) if t & x == t]
    return [sum(1 << a for a in range(1 << n) if a & x == t) for t in ts]

g3 = ((3,3,3,3), (3,3,3,3), (3,3,3,0), (3,2,0,0))
charge2 = ((0,0,0),(0,0,1))
charge3 = ((0,3,4),(2,4,5))
def charge(s,k,l,r):
    if s < 2 or k in (0,3):
        return 0
    if k == 2:
        l,r = r,l
    return (charge2 if s == 2 else charge3)[l][r]

outside = [Counter() for _ in range(4)]
C = [cells(3,x) for x in range(8)]
for p in range(256):
    us = [u for u in range(8) if p >> u & 1]
    h = Counter(x.bit_count() for x in range(8) if all(p & m for m in C[x]))
    l,r = {},{}
    for u in us:
        l[u] = max((l[v]+1 for v in us if v != u and v & u == v),default=0)
    for u in us[::-1]:
        r[u] = max((r[v]+1 for v in us if v != u and v & u == u),default=0)
    for s in range(4):
        margin = 2*sum(g3[s][t]*h[t] for t in range(4))-6*len(us)
        margin += sum(charge(s,u.bit_count(),l[u],r[u]) for u in us)
        outside[s][margin] += 1
print("outside (min margin at scale 6, tight count):",
      [(min(c),c[0]) for c in outside],flush=True)

down = [sum(1<<a for a in range(32) if a & b == a) for b in range(32)]
up = [sum(1<<a for a in range(32) if a & b == b) for b in range(32)]
families = []
def enum(rem, f, d, u):
    families.append((f,d,u))
    while rem:
        bit = rem & -rem
        rem ^= bit
        a = bit.bit_length()-1
        enum(rem & ~(down[a]|up[a]), f|bit, d|down[a], u|up[a])
enum((1<<32)-1,0,0,0)
maps = [[sum(1<<p[i] for i in range(5) if a>>i&1) for a in range(32)]
        for p in permutations(range(5))]
seen, chunks, multiplicities = set(), [], []
for f,d,u in families:
    if f in seen:
        continue
    members = [a for a in range(32) if f>>a&1]
    orb = {sum(1<<m[a] for a in members) for m in maps}
    seen.update(orb)
    rows = [(f|(z<<32), d|dz|(dz<<32), u|((u|uz)<<32), len(members)+z.bit_count())
            for z,dz,uz in families if not z & u]
    chunks.append(np.asarray(rows,dtype=np.uint64))
    multiplicities.extend([len(orb)]*len(rows))
rows = np.concatenate(chunks)
mult = np.asarray(multiplicities,dtype=np.int64)
H,D,U = rows[:,0],rows[:,1],rows[:,2]
m0 = -120*rows[:,3].astype(np.int32)
discount = np.zeros(len(rows),dtype=np.int32)
for x in range(64):
    s = x.bit_count()
    if s > 3:
        continue
    sh = np.ones(len(rows),dtype=bool)
    L,R1,R2 = (sh.copy() for _ in range(3))
    for raw in cells(6,x):
        mask = np.uint64(raw)
        sh &= (H & mask) != 0
        if s >= 2:
            L &= (~D & mask) != 0
            v = ~U & mask
            R1 &= v != 0
            R2 &= (v & (v-np.uint64(1))) != 0
    m0 += (120,100,72,30)[s]*sh
    if s == 2:
        discount += 12*(sh & L & R2)
    if s == 3:
        table = np.asarray(charge3,dtype=np.int32)
        discount += 5*sh*table[L.astype(int),R1.astype(int)+R2]
print("5-point first-fiber orbits:",len(chunks),"compressed pairs:",len(rows),
      "labeled 6-point antichains:",int(mult.sum()))
for k,m in enumerate((m0,m0-discount)):
    print("inside",k,"min margin at scale 120",int(m.min()),"tight",int(mult[m==0].sum()),
          "least positive",int(m[m>0].min()))
```

