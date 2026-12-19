```python
from math import comb
import numpy as np

# Compute an indexed lower bound for every lift of every final restriction.
# Remove m terms from M(A), add m+1 terms from A, both of sum Mx.
restrictions = [
    (16,0,1,0), (23,7,1,16), (23,7,1,23), (24,8,3,0),
    (8,24,1,8), (8,24,1,16), (15,31,1,7), (15,31,1,24),
]
P = ((np.arange(32)[:,None] >> np.arange(5)) & 1).astype(int)
T = (np.arange(1024)[:,None] >> (2*np.arange(5))) & 3
L = 4*T + 2*P[1]
bin15 = np.array([comb(15,k) for k in range(16)],dtype=object)

def layers(a, l):
    for v in (0,1):
        m0 = (a-v)%4
        m = (l-v)%16
        yield v+m0+m.sum(axis=1), comb(3,m0)*bin15[m].prod(axis=1)

X = [list(layers(a,L)) for a in range(4)]
cover = np.zeros((4096,512),dtype=bool)
counts = []
labels = []
for r,(h,c0,u,c1) in enumerate(restrictions):
    B = P[[1,2,4,8,23]] + 2*P[[0,0,0,0,h]]
    c = P[c0] + 2*P[c1]
    for b in (0,1):
        for j in range(32):
            # For these L, all unknown lift bits enter through just b and j.
            label = (r,b,j)
            idx = len(labels)
            labels.append(label)
            n = 0
            for a in range(4):
                y = (L@B + 4*a*c + 8*P[j])%16
                for k,cy in layers((u*a+2*b)%4,y):
                    for m,cx in X[a]:
                        hit = (k==m+1)
                        cover[a*1024:(a+1)*1024,idx] |= hit
                        n += sum(cx[hit]*cy[hit])
            counts.append(int(n))
    block = counts[-64:]
    print("restriction", (h,c0,u,c1), "min indexed slice count",min(block),
          "zero counts",block.count(0),flush=True)

assert all(n>0 for n in counts) and cover.any(axis=0).all()
mn = min(counts)
print("overall exact slice minimum",mn,
      "minimizers (0-based restriction index,b,j)",[l for l,n in zip(labels,counts) if n==mn])

left = np.ones(512,dtype=bool)
chosen = []
while left.any():
    i = int(cover[:,left].sum(axis=1).argmax())
    gain = int(np.count_nonzero(left & cover[i]))
    assert gain
    chosen.append((i//1024,tuple(map(int,T[i%1024])),gain))
    left &= ~cover[i]
print("explicit covering inputs (a,t,newly covered lifts), x=(a,2e1+4t):",chosen)
```
