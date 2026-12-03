```python
import itertools, math
from collections import Counter, defaultdict
import numpy as np

# Strengthen the margin test without changing the objective: on each S-face
# with S forbidden, L may be shifted by any multiple of chi_S. Every such
# shift has Fourier support among supersets of S. Use a facewise median
# to minimize the residual L1 norm, then recompute the margin and BB tests.
D, scale, n, N = 16, 16, 7, 128
I = np.arange(N)
bits = (I[:,None] >> np.arange(n)) & 1
X = 1-2*bits
wt = bits.sum(1)
W = 1-2*((bits@bits.T)&1)
ix = I[:,None]^I
Kern = np.stack([2**(n-wt)]+[2**(n-(wt-bits[:,i]+wt%2)) for i in range(n)])
cap = np.sort(Kern[0])[::-1]
faces = {}
for s in range(1,N):
    faces[s] = I[(I&s)==0,None] ^ I[(I&s)==I]
stats, examples, groups = Counter(), {}, defaultdict(list)
boxes = iter(itertools.combinations_with_replacement(range(1,D+1),n))
while True:
    batch = list(itertools.islice(boxes,1024))
    if not batch: break
    H = np.array(batch)
    ex = np.abs(H@X.T).sum(1)<=N*D
    F = ((H-1)**2) @ bits.T > D*D
    cubic = F[:,wt>=4].all(1)
    stats['raw Eabs'] += int(ex.sum())
    stats['cubic'] += int((~ex&cubic).sum())
    keys = np.packbits(F,axis=1)
    for r in np.flatnonzero(~ex&~cubic):
        groups[keys[r].tobytes()].append(batch[r])
print("distinct forbidden families in remaining grid:",len(groups))

def assess(R,H,F,label):
    A = np.abs(R)
    b = A.sum(1)-N*D*scale
    status = np.where(b<=0,1,0)
    live = np.flatnonzero(status==0)
    if not len(live): return status
    k = (2*np.cumsum(np.sort(A[live],axis=1),axis=1)<b[live,None]).sum(1)
    w = (np.where(R[live]>=0,1,-1)@W)*F
    v = w*w
    easy = (v.max(1)>4*k*k)|(v.sum(1)>4*N*k)
    status[live[easy]] = 2
    upper = np.sort(v,axis=1)[:,::-1]@cap
    for j in np.flatnonzero(~easy):
        rhs = int(k[j])**4 << 41
        if int(upper[j])**3 <= rhs: continue
        vals = Kern @ v[j,ix]
        i,t = np.unravel_index(vals.argmax(),vals.shape)
        q = int(vals[i,t])
        if q**3>rhs:
            status[live[j]] = 3
            examples.setdefault(('BB',label),(H[live[j]].tolist(),int(k[j]),int(i),int(t),q))
    return status

for key,hs in groups.items():
    F = np.unpackbits(np.frombuffer(key,dtype=np.uint8)).astype(bool)
    mins = sorted((s for s in np.flatnonzero(F)
                   if all(not F[s^(1<<i)] for i in range(n) if (s>>i)&1)),
                  key=lambda s:(int(wt[s]),-int(s)))
    for start in range(0,len(hs),256):
        H = np.array(hs[start:start+256])
        R = (H @ X.T)*scale
        for step in range(4):
            if step:
                for s in (mins if step%2 else reversed(mins)):
                    J = faces[s]
                    Z = R[:,J]*W[s,J]
                    m = J.shape[1]//2
                    part = np.partition(Z,(m-1,m),axis=2)
                    med = (part[:,:,m-1]+part[:,:,m])//2
                    R[:,J] -= med[:,:,None]*W[s,J]
            st = assess(R,H,F,step)
            for typ in (1,2,3):
                stats[(step,('Eabs','single/Parseval','BB')[typ-1])] += int((st==typ).sum())
            H,R = H[st==0],R[st==0]
            if not len(H): break
        if len(H):
            stats['unclosed'] += len(H)
            examples.setdefault('unclosed',(H[0].tolist(),mins))
assert sum(stats.values())==math.comb(D+n-1,n)
for name,c in stats.items():
    if c: print(name,c)
print("examples",examples)
```
