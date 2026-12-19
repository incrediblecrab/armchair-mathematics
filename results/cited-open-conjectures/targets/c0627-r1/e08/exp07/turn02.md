```python
import itertools as it
import os, tempfile, math
from collections import Counter
import numpy as np

miss = np.load('/tmp/egz_grid16_H_tciflv72.npy')
A = [(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)]
G = np.array([a+b for a in A for b in A], dtype=np.int16)
pow4 = 4**np.arange(6)
binary = np.array(list(it.product(range(2),repeat=11)),dtype=np.int16)
w = binary.sum(axis=1)
corr = 2*np.array(list(it.product(range(2),repeat=6))) @ pow4
packets = np.empty((len(miss),34,512),dtype=np.uint8)
hist = Counter()
status = Counter()
unresolved = []
samples = {}
for i,(h,mult) in enumerate(miss):
    H = [j for j in range(25) if int(h)>>j&1]
    f = np.zeros((34,)+(4,)*6,dtype=bool)
    f[(0,)*7] = True
    for j in H:
        u = G[j]
        old = f.copy()
        for d in (1,2,3):
            f[d:] |= np.roll(old[:-d],tuple(d*u[::-1]),axis=(1,2,3,4,5,6))
    f = f.reshape(34,-1)
    assert not f[24,0]
    packets[i] = np.packbits(f,axis=1,bitorder='little')
    s = binary @ G[H]
    keep = (w%2==0)&np.all(s%2==0,axis=1)&(w!=0)
    t = 24-w[keep]//2
    target = ((-s[keep]//2)%4) @ pow4
    # Subtracting a binary correction times two is XOR on the high bits.
    coverage = f[t[:,None],target[:,None]^corr].sum(axis=1)
    best = int(coverage.max(initial=0))
    central = int(f[16].sum())
    hist[(central,best)] += int(mult)
    if best==64:
        typ = 'single heavy-only even mask covers all twists'
    elif np.any(f.all(axis=1)):
        typ = 'some full layer; needs a suitable low digit'
    else:
        typ = 'no full layer or single universal heavy-only even mask'
    status[typ] += int(mult)
    if best!=64:
        unresolved.append((i,int(h),int(mult),central,best))
    if (central,best) not in samples:
        samples[central,best] = (int(h),[int(f[t].sum()) for t in (12,16,18,19,20,21,22,23,24)],
                                 sorted(Counter(map(int,coverage)).items()))
print("central F16 size, best heavy-only even-mask coverage of 64 -> labeled count:",sorted(hist.items()))
print("status:",status,"unresolved reps:",len(unresolved))
print("one diagnostic per stratum (H mask; F12,16,18..24 sizes; even-mask coverage histogram):")
for k,v in sorted(samples.items()):
    print(k,v)
fd,path = tempfile.mkstemp(prefix='egz_grid16_F_',suffix='.npy')
with os.fdopen(fd,'wb') as file:
    np.save(file,packets)
print("F file (same representative order; little-endian residue bits):",path)
```
