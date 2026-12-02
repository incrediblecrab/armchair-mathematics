```python
from fractions import Fraction
from itertools import combinations
import numpy as np

# Disintegrate the proposed inequality by its first point e:
# is W3(M)/A(M) >= W2(M/e)/A(M/e) separately for each e?
# Summing these comparisons with weights A(M/e) gives the asked inequality.
full = 2**32-2
hyp = [sum(1<<p for p in range(1,32) if (a&p).bit_count()%2==0) for a in range(1,32)]
spaces = {full}
for h in hyp:
    spaces.update([u&h for u in spaces])
V = [sorted(u for u in spaces if u.bit_count()==2**k-1) for k in range(6)]
Z = {(i,j):np.array([[(v&u)==u for v in V[j]] for u in V[i]],dtype=np.int64)
     for i in range(6) for j in range(i+1,6)}
cuts = [None]+[np.array([[u^v for v in V[k-1] if (v&u)==v] for u in V[k]],dtype=np.uint32)
                for k in range(1,6)]
rng = np.random.default_rng(20261201)
samples = {full}
for n in range(5,32):
    for _ in range(140):
        s = sum(1<<int(p) for p in rng.choice(np.arange(1,32),n,replace=False))
        if not any((s&h)==s for h in hyp):
            samples.add(s)
# Include every restriction containing a full complementary affine piece and
# an arbitrary subset of one fixed plane, line, or affine 3-space.
for hole in (127<<1, sum(1<<p for p in range(8,16)),sum(1<<p for p in (1,2,3))):
    t = hole
    while True:
        samples.add((full^hole)|t)
        if not t: break
        t = (t-1)&hole

def test(ss):
    ss = np.array(ss,dtype=np.uint32)
    live = [np.ones((len(ss),1),dtype=np.int64)]
    for k in range(1,6):
        live.append(((ss[:,None,None]&cuts[k])!=0).all(axis=2).astype(np.int64))
    lo = [live[0]]
    for j in range(1,6):
        lo.append(-live[j]*sum(lo[i]@Z[i,j] for i in range(j)))
    hi = [None]*5+[live[5]]
    for i in reversed(range(5)):
        hi[i] = -live[i]*sum(hi[j]@Z[i,j].T for j in range(i+1,6))
    A = abs(lo[5])
    T = (abs(lo[3]*hi[3])).sum(axis=1)[:,None]
    Ae = abs(hi[1])
    weighted_lines = (abs(hi[3])@Z[2,3].T)*live[2]
    Te = live[1]*(weighted_lines@Z[1,2].T - abs(hi[3])@Z[1,3].T)
    gaps = Ae*T-A*Te
    assert (Te>=0).all() and (gaps.sum(axis=1)>0).all()
    return [(int(s),p+1,int(a),int(t),int(ae),int(te))
            for s,a,t,aer,ter in zip(ss,A[:,0],T[:,0],Ae,Te)
            for p,(ae,te) in enumerate(zip(aer,ter)) if ae]

witness = None
equal = fails = total = 0
bad_shapes = set()
samples = sorted(samples)
for start in range(0,len(samples),96):
    for s,e,a,t,ae,te in test(samples[start:start+96]):
        total += 1
        g = ae*t-a*te
        equal += (g==0)
        if g<0:
            fails += 1
            bad_shapes.add(s.bit_count())
        ratio = Fraction(ae*t,a*te)
        if witness is None or ratio<witness[0]:
            witness = (ratio,s,e,a,t,ae,te)
v,s,e,a,t,ae,te = witness
print("Spanning binary masks, pointed tests, failures, equalities:",len(samples),total,fails,equal)
print("Sizes with a failed point:",sorted(bad_shapes))
print("Lowest pointed quotient, points, e, (A,W3,A_e,W2(M/e)):",
      v,[p for p in range(1,32) if s&(1<<p)],e,(a,t,ae,te))
print("All pointed data for that restriction: e, A_e, W2(M/e), signed margin")
for _,e,a,t,ae,te in test([s]):
    print(e,ae,te,ae*t-a*te)
```
