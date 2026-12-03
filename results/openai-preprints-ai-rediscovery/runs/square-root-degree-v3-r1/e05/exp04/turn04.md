```python
from collections import defaultdict
import numpy as np
from numpy.polynomial import polynomial as pol

def profiles5():
    masks = range(16)
    W = np.array([[(-1)**((u&x).bit_count()) for u in masks] for x in masks],dtype=np.int16)
    bits = (np.arange(65536,dtype=np.int32)[:,None]>>np.arange(16))&1
    v = (2*bits-1).astype(np.int16)@W
    groups = defaultdict(list)
    for row in v[v[:,15]==0]:
        groups[tuple(row[[7,11,13,14]])].append(row)
    proj = np.zeros((32,9),dtype=np.int32)
    triples = [u for u in range(32) if u.bit_count()==3]
    coords = [[u for u in range(32) if u>>i&1] for i in range(5)]
    for u in range(32):
        k = u.bit_count()
        if k<=3:
            proj[u,k] = 1
            for i in range(5):
                if u>>i&1:
                    proj[u,4+i] = 65**(k-1)
    profiles = set()
    for group in groups.values():
        t = np.array(group)
        for block in np.array_split(t,(len(t)+31)//32):
            a,b = block[:,None,:],t[None,:,:]
            w = np.concatenate((a+b,a-b),axis=2).reshape(-1,32)
            keep = (w[:,triples]!=0).any(1)
            for masks in coords: keep &= (w[:,masks]!=0).any(1)
            w = w[keep]
            assert not (w%8).any()
            p = (w//8)@proj
            p[:,4:] = np.sort(abs(p[:,4:]),axis=1)
            profiles.update(tuple(map(int,r)) for r in np.unique(p,axis=0))
    def unpack(x):
        a = (x+32)%65-32
        x = (x-a)//65
        b = (x+32)%65-32
        return (a,b,(x-b)//65)
    return {(r[:4],tuple(unpack(x) for x in r[4:]),3) for r in profiles}

def orientations(word,n,d):
    N = 1<<n
    w = [sum((2*((word>>x)&1)-1)*(-1)**((x&u).bit_count()) for x in range(N)) for u in range(N)]
    assert max(u.bit_count() for u in range(N) if w[u])==d and all(4*a%N==0 for a in w)
    out = set()
    for f in range(N):
        for e in (-1,1):
            g,hs = [0]*4,[[0]*3 for _ in range(n)]
            for u,raw in enumerate(w):
                if not raw: continue
                a = e*(-1)**((f&u).bit_count())*4*raw//N
                k = u.bit_count()
                g[k] += a
                for i in range(n):
                    if u>>i&1: hs[i][k-1] += a
            out.add((tuple(g),tuple(sorted(min(tuple(h),tuple(-a for a in h)) for h in hs)),d))
    return out

S = profiles5()
data = defaultdict(set)
for g,hs,d in S | orientations(0xe0ecea7f01a8c8f8,6,3) | orientations(0x17,3,3) | orientations(1,2,2):
    data[g,d].add(hs)
m = np.linspace(0,1-1.e-6,4001)
summaries = []
for (g,d),hss in data.items():
    G = np.array(g)/4
    R,rem = pol.polydiv(pol.polysub([1],pol.polymul(G,G)),[1,0,-1])
    assert np.max(abs(rem))<1.e-10
    R = pol.polyval(m,R)
    assert np.all(R>0)
    A = np.maximum.reduce([sum(abs(pol.polyval(m,h)) for h in hs)/4 for hs in hss])
    summaries.append((g,d,R,A))
# A cycle telescopes if A/sqrt(d) <= ((1-G^2)/(1-m^2))^p for every gate.
lower = (0,None)
upper = (1,None)
for g,d,R,A in summaries:
    Z = np.log(np.maximum(1.e-50,A)/np.sqrt(d))
    for cond,op in [(R>1+1.e-9,1),(R<1-1.e-9,-1)]:
        ii = np.nonzero(cond)[0]
        if len(ii):
            scores = Z[ii]/np.log(R[ii])
            j = np.argmax(op*scores)
            witness = (scores[j],(g,d,m[ii[j]],R[ii[j]],A[ii[j]]))
            if op==1 and witness[0]>lower[0]: lower = witness
            if op==-1 and witness[0]<upper[0]: upper = witness
print("Numerical necessary exponent window (positive biases suffice by reflection):",lower,upper)
for p in (2/3,0.7,0.75,0.8,5/6,0.875,(lower[0]+upper[0])/2):
    worst = (0,None)
    for g,d,R,A in summaries:
        z = A/(np.sqrt(d)*R**p)
        i = z.argmax()
        if z[i]>worst[0]: worst = z[i],(g,d,m[i],A[i],R[i])
    print("p, worst normalized step, witness:",p,*worst)
```
