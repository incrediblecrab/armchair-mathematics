```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
import numpy as np

def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)]
            + [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i != 1]
            + [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

X, Z = A(1), A(5)
S = [(x,y,z) for x,y in X for z,v in Z if v == y]
P = np.array(S, dtype=np.int64)
print("potential points by layer:", sorted(Counter(P[:,1]).items()), flush=True)

def active(B):
    D = defaultdict(list)
    for (x,y),(z,w) in combinations(B,2):
        a,b = z-x,w-y
        g = gcd(a,b)
        if b<0 or (b==0 and a<0):
            a,b = -a,-b
        D[a//g,b//g].append(((x,y),(z,w)))
    return {p for chords in D.values() if len(chords)==2
            for chord in chords for p in chord}

U,V = active(X),active(Z)
free = [p for p in S if (p[0],p[1]) not in U and (p[2],p[1]) not in V]
print("cells invisible to both twice-direction products:",
      sorted(Counter(p[1] for p in free).items()), flush=True)

# For subsequent mask pruning: find exceptional normals where an occupied
# noncollinear triangle could change m beyond the separate secant-line losses.
# Count every unordered noncollinear triangle, not just triples on three layers.
J,K = np.triu_indices(len(P),1)
counts = Counter()
for i in range(len(P)-2):
    start = int(np.searchsorted(J,i+1))
    v = P[J[start:]]-P[i]
    w = P[K[start:]]-P[i]
    a,b,c = np.cross(v,w).T
    keep = (a!=0) & (c!=0)  # axis-shadow normals already certified by construction
    a,b,c = a[keep],b[keep],c[keep]
    g = np.gcd(np.gcd(abs(a),abs(b)),abs(c))*np.sign(a)
    a,b,c = a//g,b//g,c//g
    assert np.all((abs(b)<4096)&(abs(c)<128))
    keys,nums = np.unique((a*8192+b+4096)*256+c+128, return_counts=True)
    counts.update(dict(zip(keys.tolist(),nums.tolist())))
hist = Counter(counts.values())
print("mixed normals supporting a potential noncollinear triple:", len(counts))
print("histogram through 30 triangles:", sorted((n,hist[n]) for n in hist if n<=30))
print("number of normals through cutoff:",
      [(t,sum(v for n,v in hist.items() if n<=t)) for t in (50,100,200,500)])
print("smallest triangle multiplicity and sample normal keys:",
      min(hist), [k for k in counts if counts[k]==min(hist)][:10])
```
