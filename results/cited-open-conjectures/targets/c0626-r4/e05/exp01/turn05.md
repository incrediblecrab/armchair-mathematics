```python
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Lift from long coordinates divisible by four to those divisible by two.
# For l=2z, C=B+4J (mod 8), and only d mod 2 matters in the short row.
# At parity p=z mod 2 the six unknown output bits are (Jp, d.p).
restrictions = [
    (16,0,1,0), (23,7,1,16), (23,7,1,23), (24,8,3,0),
    (8,24,1,8), (8,24,1,16), (15,31,1,7), (15,31,1,24),
]
P = ((np.arange(32)[:,None] >> np.arange(5)) & 1).astype(np.int16)
T = ((np.arange(1024)[:,None] >> (2*np.arange(5))) & 3).astype(np.int16)
cols = [1,2,4,8,23]

def lengths(a, l):
    return (a + l.sum(axis=-1), 1 + (a-1)%4 + ((l-1)%16).sum(axis=-1))

def get_domains(B, c, u):
    domains = np.ones((32,64), dtype=bool)
    for p in range(32):
        l = 2*P[p] + 4*T
        image = l @ B
        for a in range(4):
            hvals = np.flatnonzero(domains[p,:32] | domains[p,32:])
            if not len(hvals):
                break
            yl = (image[None,:,:] + 4*a*c + 8*P[hvals,None,:]) % 16
            X = lengths(a,l)
            for bit in (0,1):
                ids = hvals + 32*bit
                Y = lengths((u*a+2*bit)%4,yl)
                bad = np.zeros(len(ids), dtype=bool)
                for j in X:
                    for k in Y:
                        bad |= np.any(np.abs(j-k)==1,axis=1)
                domains[p,ids] &= ~bad
    domains[0,1:] = False
    return domains

def var(p,i):
    return 6*p+i+1

linear = [[-var(0,i)] for i in range(6)]
for p in range(1,32):
    b = p & -p
    if b == p:
        continue
    for i in range(6):
        x,y,z = var(b,i),var(p^b,i),var(p,i)
        linear.extend(([x,y,-z],[x,-y,z],[-x,y,z],[-x,-y,-z]))

stats = Counter()
for h,c0,u,c1 in restrictions:
    B = P[cols] + 2*P[[0,0,0,0,h]]
    c = P[c0] + 2*P[c1]
    D = get_domains(B,c,u)
    sizes = D.sum(axis=1)
    empty = np.flatnonzero(sizes==0).tolist()
    print("restriction", (h,c0,u,c1), "empty parities",empty,
          "domain-size histogram",sorted(Counter(map(int,sizes[1:])).items()),flush=True)
    if empty:
        continue
    exclusions = [[var(int(p),i)*(-1 if (int(k)>>i)&1 else 1) for i in range(6)]
                  for p,k in zip(*np.where(~D))]
    with Solver(name="g4",bootstrap_with=linear+exclusions) as sol:
        models = []
        while len(models)<1001 and sol.solve():
            pos = {k for k in sol.get_model() if k>0}
            hp = tuple(sum(1<<i for i in range(6) if var(1<<j,i) in pos)
                       for j in range(5))
            vals = [0]*32
            for p in range(1,32):
                b = p & -p
                vals[p] = vals[p^b] ^ hp[b.bit_length()-1]
            assert D[np.arange(32),vals].all()
            models.append(hp)
            sol.add_clause([var(1<<j,i)*(-1 if hp[j]>>i&1 else 1)
                            for j in range(5) for i in range(6)])
        print("linear lifts:",len(models) if len(models)<1001 else ">=1001",
              "first models (five 6-bit columns):",models[:40],flush=True)
        stats["restrictions admitting a linear lift"] += bool(models)
        stats["models found"] += len(models)
print("totals, no orbit multiplier:",dict(stats))
```
