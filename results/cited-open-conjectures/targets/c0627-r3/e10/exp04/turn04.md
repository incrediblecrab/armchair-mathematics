```python
import numpy as np
from math import comb
from collections import Counter

# Drop the singleton. A blocking line on the 17 doubled sites works for
# every choice of the 18th site. Test ALL such cores on the F_27 parabola.
E = np.arange(27)
a, b, c = (E[:,None] // np.array([1,3,9]) % 3).T
def enc(x,y,z):
    return x%3 + 3*(y%3) + 9*(z%3)
add = enc(a[:,None]+a,b[:,None]+b,c[:,None]+c)
def mul(i,j):
    A,B,C = a[i],b[i],c[i]
    D,F,H = a[j],b[j],c[j]
    v,w = B*H+C*F,C*H
    return enc(A*D+v,A*F+B*D+v+w,A*H+B*F+C*D+w)
sq = mul(E,E)
cube = mul(sq,E)
P = np.column_stack((a,b,c,a[sq],b[sq],c[sq])).astype(np.int16)

# x -> alpha*x^(3^j)+beta induces an affine automorphism of (x,x²).
perms = np.array([add[mul(alpha,f),beta] for f in (E,cube,cube[cube])
                  for alpha in range(1,27) for beta in E])
assert len(np.unique(perms,axis=0)) == 2106
bits = np.left_shift(np.uint32(1),perms.astype(np.uint32))
lut = np.zeros((3,512,len(perms)),dtype=np.uint32)
for block in range(3):
    for j in range(9):
        lut[block,1<<j:2<<j] = lut[block,:1<<j] | bits[:,9*block+j]

# Orbit enumeration on the ten omitted sites, with packed membership bits.
seen = bytearray(1<<24)
buf = np.frombuffer(seen,dtype=np.uint8)
reps = []
h = (1<<10)-1
while h < 1<<27:
    if not (seen[h>>3] & (1<<(h&7))):
        orb = np.unique(lut[0,h&511] | lut[1,(h>>9)&511] | lut[2,h>>18])
        np.bitwise_or.at(buf,orb>>3,(1<<(orb&7)).astype(np.uint8))
        reps.append((h,len(orb)))
    lo = h & -h
    nxt = h+lo
    h = nxt | (((nxt^h)//lo)>>2)
assert sum(sz for _,sz in reps) == comb(27,17)
print("17-site core orbits",len(reps),"labelled",comb(27,17),flush=True)

def kernel(sites):
    A = np.vstack((np.ones(len(sites),dtype=np.int16),P[sites].T))
    piv = []
    for j in range(len(sites)):
        i = len(piv)
        nz = np.flatnonzero(A[i:,j])
        if not len(nz): continue
        t = i+nz[0]
        A[[i,t]] = A[[t,i]]
        A[i] = A[i]*A[i,j]%3
        v = A[:,j].copy()
        v[i] = 0
        A = (A-v[:,None]*A[i])%3
        piv.append(j)
    free = sorted(set(range(len(sites)))-set(piv))
    B = np.zeros((len(free),len(sites)),dtype=np.int16)
    B[:,free] = np.eye(len(free),dtype=np.int16)
    B[:,piv] = -A[:len(piv),free].T%3
    return B

def score(u):
    # Sum the indexed contributions of both legal orientations.
    n1 = (u==1).sum(axis=-1,dtype=np.int32)
    n2 = (u==2).sum(axis=-1,dtype=np.int32)
    return ((n1+2*n2==21) << n1) + ((2*n1+n2==21) << n2)

def findline(sites,seed):
    B = kernel(sites)
    rng = np.random.default_rng(seed)
    for it in range(64):
        v,w = rng.integers(0,3,size=(2,256,len(B)),dtype=np.int16) @ B % 3
        four = (v,w,(v+w)%3,(v-w)%3)
        scores = np.stack([score(u) for u in four])
        mins = scores.min(axis=0)
        j = int(np.argmax(mins))
        if mins[j]:
            A = np.stack([u[j] for u in four])
            assert not np.any(A@P[sites]%3) and not np.any(A.sum(axis=1)%3)
            assert all(any(sum(z)==21 for z in (u,-u%3)) for u in A)
            return int(mins[j]),it+1,[''.join(map(str,row)) for row in A[:2]]
    return 0,64,[]

hist = Counter()
misses = []
worst = None
max_batches = 0
for h,sz in reps:
    sites = [i for i in range(27) if not h>>i&1]
    lb,it,rows = findline(sites,h)
    hist[lb] += sz
    max_batches = max(max_batches,it)
    if not lb:
        misses.append(h)
    elif worst is None or lb < worst[0]:
        worst = (lb,sites,rows)
print("certified labelled lower bounds",sorted(hist.items()),
      "max 256-pair batches",max_batches,"unresolved orbit count",len(misses),
      "first unresolved omission masks",misses[:20],"weakest line example",worst)
```
