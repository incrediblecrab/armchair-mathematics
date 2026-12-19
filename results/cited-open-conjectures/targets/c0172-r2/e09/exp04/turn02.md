```python
from itertools import product
from collections import Counter
import numpy as np

# Standard tile order: inner L,R; outer R, right middle, left middle, L;
# then the two interior vertices (original labels 1,5).
rim = (2,0,3,6,7,4)
faces0 = [(0,1,2),(0,1,3),(1,2,4),(1,3,4),
          (3,4,5),(3,5,6),(4,5,7),(5,6,7)]
C = np.array([(0,r,*w) for r in range(2) for w in product(range(4),repeat=6)],
             dtype=np.uint8).T.copy()
bits = (1 << C).astype(np.uint8)
pc = np.array([i.bit_count() for i in range(16)],np.uint8)
def endpoint(v,i,N):
    seen = np.bitwise_or.reduce(bits[sorted(N[v])],axis=0)
    assert np.all(seen & bits[i])
    t = np.zeros(len(seen),np.int16)
    for x in range(4):
        two = (pc[seen]==2) & (C[i]!=x) & ((seen & (1<<x))!=0)
        t[two] = (1+x-(C[i][two]<x).astype(np.int16))
    t[pc[seen]>=3] = 4
    return t

raw = []
for sign in (1,-1):
    for shift in range(6):
        order = [rim[(shift+sign*i)%6] for i in range(6)]+[1,5]
        F = [tuple(map(order.index,f)) for f in faces0]
        N = [set() for _ in range(8)]
        R = np.zeros(C.shape[1],np.uint16)
        cov = [0]*256
        for j,(a,b,c) in enumerate(F):
            for v in (a,b,c): N[v].update({a,b,c}-{v})
            R |= ((C[a]!=C[b]) & (C[a]!=C[c]) & (C[b]!=C[c])).astype(np.uint16)<<j
        for m in range(1,256):
            j = (m & -m).bit_length()-1
            cov[m] = cov[m^(1<<j)] | sum(1<<v for v in F[j])
        B = np.zeros(C.shape[1],np.uint16)
        for v in (3,4,6,7):
            seen = np.bitwise_or.reduce(bits[sorted(N[v])],axis=0)
            B |= (pc[seen]<min(3,len(N[v]))).astype(np.uint16)<<v
        left,right = endpoint(5,0,N),endpoint(2,1,N)
        idx0 = ((C[1].astype(np.int16)*4+C[5])*4+C[2])*25
        for m in range(256):
            valid = ((R&m)==m) & ((B & (255^cov[m]))==0)
            a = 4 if cov[m] & (1<<5) else left
            b = 4 if cov[m] & (1<<2) else right
            T = np.bincount((idx0+5*a+b)[valid],minlength=800).reshape(2,4,4,5,5)>0
            # 4 = locally satisfied; 1..3 = a specific additional color;
            # 0 = just the guaranteed color of the adjacent inner vertex.
            T[:,:,:,:4,:] |= T[:,:,:,4:5,:]
            T[:,:,:,0,:] |= np.any(T,axis=3)
            T[:,:,:,:,:4] |= T[:,:,:,:,4:5]
            T[:,:,:,:,0] |= np.any(T,axis=4)
            raw.append(np.packbits(T.ravel(),bitorder='little'))
A = np.array(raw)
np.savez_compressed('square_collar_tile_tables_v1.npz',tables=A)
tables = [int.from_bytes(row.tobytes(),'little') for row in A]

def minima(ts):
    ans = []
    for t in sorted(set(ts),key=int.bit_count):
        if not any((t & x)==x for x in ans):
            ans.append(t)
    return ans
for name,ts in [('all',tables),('distinct inner ends',[t>>400 for t in tables])]:
    mins=minima(ts)
    print(name,'raw/unique/minimal',len(ts),len(set(ts)),len(mins),
          'minimal sizes',sorted(Counter(map(int.bit_count,mins)).items()))
T = np.unpackbits(A,axis=1,bitorder='little').reshape(-1,2,4,4,5,5)
for u in range(2):
    print("inner 0"+str(u),"number of outer color pairs with both endpoints locally satisfied:",
          sorted(Counter(T[:,u,:,:,4,4].sum(axis=(1,2)).tolist()).items()))
print("reference tile (inner 2->0, marks 0x0f) outer color pairs with both endpoints locally satisfied:",
      [np.argwhere(T[15,u,:,:,4,4]).tolist() for u in range(2)])
```
