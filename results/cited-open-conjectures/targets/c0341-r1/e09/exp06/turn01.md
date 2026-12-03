```python
import itertools as it
import numpy as np
from collections import Counter

rim = [(0,1),(1,2),(0,2)]
edges = [e for e in it.combinations(range(6),2)
         if e not in rim and e not in [(0,3),(1,4),(2,5)]]
all_edges = rim + edges
idx = {e:i for i,e in enumerate(all_edges)}
cycles = []
for n in range(3,7):
    for p in it.permutations(range(6),n):
        if p[0] != min(p) or p[1] > p[-1]:
            continue
        es = [tuple(sorted((p[i-1],p[i]))) for i in range(n)]
        if all(e in idx for e in es):
            cycles.append([idx[e] for e in es])
N = 4**9
digits = ((np.arange(N)[:,None] // (4**np.arange(8,-1,-1))) % 4).astype(np.int16)
# Digit r means an even path of length 8-2r and an odd one of length 1+2r.
print("nonboundary edge order:", edges, "core cycles:", Counter(map(len,cycles)))

def eligible(gaps):
    live = np.arange(N)
    for cyc in cycles:
        de,do = np.zeros(len(live),np.int16),np.full(len(live),99,np.int16)
        for j in cyc:
            if j < 3:
                l = gaps[j]
                if l % 2:
                    de,do = do+l,de+l
                else:
                    de,do = de+l,do+l
            else:
                r = digits[live,j-3]
                e,o = 8-2*r,1+2*r
                de,do = np.minimum(de+e,do+o),np.minimum(do+e,de+o)
        live = live[do >= 9]
    return live

cols = [m for m in range(128) if m.bit_count()==3]
def sig(a,b,c):
    return ((a&b).bit_count(),(b&c).bit_count(),(c&a).bit_count(),
            (a&b&c).bit_count())
reps = {}
for a,b,c in it.product(cols,repeat=3):
    reps.setdefault(sig(a,b,c),(a,b,c))
keys = sorted(reps)
pop = np.array([m.bit_count() for m in range(128)],dtype=np.int32)
inside = np.array(list(it.product(cols,repeat=3)),dtype=np.int32).T
def seam_ok(s,g):
    return all((d%2==1 and 2*x+1<=d) or (d%2==0 and 2*(3-x)<=d)
               for x,d in zip(s[:3],g))
def table(s):
    v = list(reps[s])+list(inside)
    code = np.zeros(inside.shape[1],dtype=np.int32)
    for i,j in edges:
        code = 4*code+pop[v[i]&v[j]]
    ok = np.zeros(N,dtype=bool)
    ok[code] = True
    # Change exact intersection digit x to allowed edge digit r=x or x+1.
    for i in range(9):
        v = ok.reshape(4**i,4,4**(8-i))
        v[:,1:,:] = v[:,1:,:] | v[:,:-1,:]
    return ok

for gaps in [(3,3,3),(2,3,4)]:
    live = eligible(gaps)
    orbits = [s for s in keys if seam_ok(s,gaps)]
    assert len(orbits)<63
    masks = np.zeros(len(live),dtype=np.int64)
    for j,s in enumerate(orbits):
        masks |= table(s)[live].astype(np.int64)<<j
    counts = Counter(map(int,masks))
    minimal = sorted(m for m in counts if not any(n!=m and n&m==n for n in counts))
    print("GAPS",gaps,"eligible",len(live),"distinct tables",len(counts),
          "minimal",len(minimal),"empty",counts[0],flush=True)
    print("orbit key (01,12,20,012):",orbits)
    print("minimal masks, multiplicities and first digit words:",
          [(m,counts[m],''.join(map(str,digits[live[np.flatnonzero(masks==m)[0]]])))
           for m in minimal])
    print("common orbits:",[s for j,s in enumerate(orbits)
                           if all(m&(1<<j) for m in minimal)],flush=True)
```
