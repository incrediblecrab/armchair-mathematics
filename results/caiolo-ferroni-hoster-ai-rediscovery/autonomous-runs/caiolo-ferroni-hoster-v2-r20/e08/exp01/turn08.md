```python
from fractions import Fraction
from math import lcm
import numpy as np

# Weisner's theorem, averaged over a point in a simple matroid on n points:
# n A = sum_H (n-|H|) A_H,    (n-1) U = sum_H (n-|H|) U_H.
# The second identity applies Weisner in M/p for each ordered pair p != e;
# different e giving the same point in M/p are counted with multiplicity.
# Apply both identities twice, stopping at planes F. Set
# K_F = sum_{H>F} (n-|H|)(|H|-|F|)/(n |H|).
# Then A=sum_F A_F K_F. Replacing A_F by U_F gives a lower bound for U.
# Does this *uninflated* plane average already dominate J/T?
# If so, the finite-population correction gives the sharp full-PG bound.

full = 2**32-2
hyp = [sum(1<<p for p in range(1,32) if (a&p).bit_count()%2==0) for a in range(1,32)]
spaces = {full}
for h in hyp:
    spaces.update([u&h for u in spaces])
V = [sorted(u for u in spaces if u.bit_count()==2**k-1) for k in range(6)]
Z = {(i,j):np.array([[(v&u)==u for v in V[j]] for u in V[i]],dtype=np.int64)
     for i in range(6) for j in range(i+1,6)}
cuts = [None]+[np.array([[v^u for u in V[k-1] if u&v==u] for v in V[k]],dtype=np.uint32)
                for k in range(1,6)]
D = lcm(*range(1,16))

def evaluate(batch):
    s = np.array(batch,dtype=np.uint32)
    live = [np.ones((len(s),1),dtype=np.int64)]
    for k in range(1,6):
        live.append(((s[:,None,None]&cuts[k])!=0).all(axis=2).astype(np.int64))
    lo = [live[0]]
    for j in range(1,6):
        lo.append(-live[j]*sum(lo[i]@Z[i,j] for i in range(j)))
    hi = [None]*5+[live[5]]
    for i in reversed(range(5)):
        hi[i] = -live[i]*sum(hi[j]@Z[i,j].T for j in range(i+1,6))
    A,U = abs(lo[5]),abs(hi[1]).sum(axis=1,keepdims=True)
    n = live[1].sum(axis=1,keepdims=True)
    size = {j:live[1]@Z[1,j] for j in (2,3,4)}
    Af = abs(lo[3])
    Uf = ((size[2]*live[2])@Z[2,3]-size[3])*live[3]
    T = (Af*abs(hi[3])).sum(axis=1,keepdims=True)
    J = (Uf*abs(hi[3])).sum(axis=1,keepdims=True)
    h,f = size[4],size[3]
    def K(offset):
        pre = live[4]*(n-h)*(D//np.maximum(1,h-offset))
        return (pre*h)@Z[3,4].T-f*(pre@Z[3,4].T)
    K0,K1 = K(0),K(1)
    assert np.array_equal((Af*K0).sum(axis=1,keepdims=True),n*D*A)
    assert np.array_equal((Uf*K1).sum(axis=1,keepdims=True),(n-1)*D*U)
    uninflated = (Uf*K0).sum(axis=1,keepdims=True)
    mx = (h*live[4]).max(axis=1,keepdims=True)
    nums = (uninflated*T,U*T*(n-1)*(mx-1),U*T)
    dens = (n*D*A*J,A*J*n*mx,A*J)
    return [[(int(i),int(j)) for i,j in zip(u.ravel(),v.ravel())] for u,v in zip(nums,dens)]

rng = np.random.default_rng(55031)
samples = {full}
for n in range(5,32):
    for _ in range(200):
        s = sum(1<<int(p) for p in rng.choice(np.arange(1,32),n,replace=False))
        if not any((s&h)==s for h in hyp): samples.add(s)
# Include all subsets in a plane hole, and the rank-five projective cones
# over every spanning binary rank-three base.
for t in range(128):
    p = t<<1
    samples.add((full&~254)|p)
    if not any(p&h==p for h in V[2]):
        samples.add(sum(1<<i for i in range(1,32) if i<4 or p>>(i>>2)&1))
samples = sorted(samples)
ext = [None]*3
counts = [[0,0,0] for _ in range(3)]
for j in range(0,len(samples),96):
    chunk = samples[j:j+96]
    out = evaluate(chunk)
    for k,line in enumerate(out):
        for s,(u,v) in zip(chunk,line):
            counts[k][(u>v)-(u<v)+1] += 1
            if ext[k] is None or u*ext[k][1]<v*ext[k][0]:
                ext[k]=(u,v,s)
print("Spanning binary masks:",len(samples))
for label,(u,v,s),cnt in zip(("uninflated plane average / flag average",
                               "actual ratio / [n hmax / ((n-1)(hmax-1))]",
                               "actual ratio"),ext,counts):
    print(label,"(<,=,>):",cnt,"min:",Fraction(u,v),
          "points:",[p for p in range(1,32) if s>>p&1])
```
