```python
from itertools import permutations
from math import gcd
import numpy as np

# Project the AGL/C13 exact-cover equations by recording, at each
# position, which of four specified four-label blocks occurs there.
# z(w) counts actual selected permutations, not double cosets.
# Q z = (24^4/2) 1. Only (4,4,4,4) among the content-zero shapes
# dominates (4,4,4,4); its affine-fixed multiplicity in turn 1 was 2.
# Thus every projected solution lies in an affine plane.
bases = []
for a in range(1,16):
    for b in range(1,16):
        if b == a: continue
        s = (0,a,b,a^b)
        for c in range(1,16):
            if c in s: continue
            h = s + tuple(x^c for x in s)
            for d in range(1,16):
                if d not in h: bases.append(h + tuple(x^d for x in h))
G = (np.array(bases,np.uint8)[:,None,:] ^ np.arange(16,dtype=np.uint8)[None,:,None]).reshape(-1,16)
assert len(G)==322560
seeds = [
    list(range(16)),
    [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15],
    [0,1,2,4,3,5,6,7,8,9,10,12,11,13,14,15],
    [0,1,2,3,4,5,8,9,6,10,12,15,7,11,13,14],
]
rng = np.random.default_rng(20261203)
seeds += [rng.permutation(16).tolist() for _ in range(12)]
def word(p):
    w = np.empty(16,np.uint8)
    w[p] = np.repeat(np.arange(4),4)
    return w
words = [word(s) for s in seeds] + [word(rng.permutation(16)) for _ in range(120)]
for _ in range(100):
    w = words[int(rng.integers(16))].copy()
    i,j = rng.choice(16,2,replace=False)
    w[i],w[j] = w[j],w[i]
    words.append(w)
def orbit(seed):
    a = G[:,seed].reshape(-1,4,4)
    masks = (np.uint32(1)<<a.astype(np.uint32)).sum(2).astype(np.uint16)
    masks.sort(axis=1)
    masks = np.unique(masks.view(np.uint64).ravel()).view(np.uint16).reshape(-1,4)
    lut = np.zeros((65536,4),np.uint8)
    for m in np.unique(masks):
        lut[m] = [i for i in range(16) if int(m)>>i&1]
    cols = lut[masks]
    flat = cols.reshape(-1,16)
    neg = np.zeros(len(flat),bool)
    for i in range(16):
        for j in range(i):
            neg ^= flat[:,j]>flat[:,i]
    return cols, np.where(neg,-1,1)
sg = np.zeros(256,np.int8)
for p in permutations(range(4)):
    sg[sum(v*(4**i) for i,v in enumerate(p))] = (-1)**sum(p[j]>p[i] for i in range(4) for j in range(i))
def evaluate(orb,w):
    cols,orientation=orb
    v=w[cols]
    k=v[:,:,0]+4*v[:,:,1]+16*v[:,:,2]+64*v[:,:,3]
    return int(np.dot(orientation,sg[k].prod(1)))
F = []
for si,s in enumerate(seeds):
    o=orbit(s)
    vals=[evaluate(o,w) for w in words[:20]]
    if not any(vals): continue
    if F and not any(vals[i]*F[0][j]!=vals[j]*F[0][i] for i in range(20) for j in range(i)): continue
    vals += [evaluate(o,w) for w in words[20:]]
    fac=gcd(*vals)
    F.append([x//fac for x in vals])
    print("basis seed, orbit size, normalization:",si,len(o[0]),fac,flush=True)
    if len(F)==2: break
assert len(F)==2
# Stabilizers of ordered words act freely on selected permutations.
H=[]
for w in words:
    inds=np.flatnonzero(w==0)
    g=G[np.all(w[G[:,inds].T].T==0,axis=1)]
    H.append(int(np.count_nonzero(np.all(w[g]==w,axis=1))))
f,g=F
def det(i,j): return f[i]*g[j]-f[j]*g[i]
i,j=max(((i,j) for i in range(len(words)) for j in range(i) if det(i,j)),
        key=lambda ij:H[ij[0]]*H[ij[1]])
D=det(i,j)
print("anchor words (color strings, stabilizer, basis values):",
      [(''.join(map(str,words[k])),H[k],f[k],g[k]) for k in (i,j)])
# Each of the 24 within-block swaps contributes z(w) on the diagonal.
bound=24**4//2//24
sol=[]
for x in range(0,bound+1,H[i]):
    for y in range(0,bound+1,H[j]):
        # z = 6912/5 + (a*f+b*g)/(5*D).
        a=(5*x-6912)*g[j]-(5*y-6912)*g[i]
        b=f[i]*(5*y-6912)-f[j]*(5*x-6912)
        for k in range(len(words)):
            v=6912*D+a*f[k]+b*g[k]
            if v%(5*D*H[k]) or not 0<=v//(5*D)<=bound: break
        else: sol.append((x,y))
print("words tested, anchor grid size, feasible anchor pairs:",len(words),
      (bound//H[i]+1)*(bound//H[j]+1),len(sol))
print("survivors (first 100):",sol[:100])
```
