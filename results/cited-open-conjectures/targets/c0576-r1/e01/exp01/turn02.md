```python
from itertools import combinations, product, islice
from collections import Counter
import numpy as np

E = 255
P = [17 << i for i in range(4)]
path = [P[1]|P[0], P[0]|P[2], P[2]|P[3]]
bad = {P[i]|P[j] for i,j in combinations(range(4),2) if (i,j)!=(1,3)}
cycle = [(1<<i)|(1<<((i+1)%8)) for i in range(8)]
L = [s for s in range(256) if s.bit_count()==2]
H = sorted(bad | {s for s in range(256) if s.bit_count()==3 and not any(s&B==s for B in bad)})
k = np.array([sum(l&h==l for h in H) for l in L], dtype=np.int64)
inc = np.array([[int(l&h==l) for l in L] for h in H], dtype=np.int64)
eye = np.eye(11,dtype=np.int64)
lw = np.array([eye[cycle.index(l)] if l in cycle else np.zeros(11,dtype=np.int64) for l in L])
hw = inc @ lw
for j,h in enumerate(path): hw[H.index(h)] += eye[8+j]

# Every H contains at most two cycle edges. For adjacent edges [p,H]
# forces the sum at their common p; for disjoint edges [0,H] forces it.
# Thus hw implements the *forced minimum*, plus independent path excesses.
assert max((inc @ lw).sum(axis=1))==2
feature = {s:v for s,v in zip(L+H,np.vstack([lw,hw]))}
masks = {}
for s,v in feature.items():
    assert set(v)<= {0,1}
    masks[s] = sum((1<<j) for j in np.flatnonzero(v).tolist())

# Project [L,E] exactly; strengthen with all integral dual packings for
# [0,E] and [p,E]. Omitting fractional packings can only enlarge the search.
rows = set()
for l,v in zip(L,inc.T@hw-(k-1)[:,None]*lw):
    assert set(v)<= {0,1}
    rows.add(sum(1<<j for j in np.flatnonzero(v).tolist()))
for A in [0]+[1<<i for i in range(8)]:
    choices = [(s^A,masks[s]) for s in L+H if s&A==A and masks[s]]
    def pack(start, used, features):
        rows.add(features)
        for j in range(start,len(choices)):
            block,f = choices[j]
            if not (block&used):
                assert not(f&features)
                pack(j+1,used|block,features|f)
    pack(0,0,0)
maxrows = [m for m in rows if not any(n!=m and n&m==m for n in rows)]
R = np.array([[(m>>j)&1 for j in range(11)] for m in maxrows],dtype=np.int64).T
print("distinct maximal exact necessary bounds on a:",len(maxrows), "sizes:",dict(Counter(m.bit_count() for m in maxrows)))

def C2(n): return n*(n-1)//2
def C3(n): return n*(n-1)*(n-2)//6
def batches(iterator,n):
    it=iter(iterator)
    while True:
        chunk=list(islice(it,n))
        if not chunk: return
        yield np.array(chunk,dtype=np.int64)

def search(label,chunks):
    counts=Counter()
    examples=[]
    for T in chunks:
        b=T[:,:8]; c=T@hw.T
        S=(c@inc)[:,[L.index(l) for l in cycle]]
        K=k[[L.index(l) for l in cycle]]
        lower=np.maximum(1,(T@R).max(axis=1))
        a=lower.copy()
        q0=-C3(c).sum(axis=1)+((S+1)*C2(b)-2*(K-1)*C3(b+1)).sum(axis=1)
        q1=C2(b).sum(axis=1)
        v0=-(c**3).sum(axis=1)+(3*S*b*b-2*(K-1)*b**3).sum(axis=1)
        v1=3*(b*b).sum(axis=1)
        counts["proper height tuples"]+=len(T)
        counts["lower below additive pencil+path bound"]+=int((lower < b.sum(axis=1)+T[:,8:].sum(axis=1)-T[:,8:].min(axis=1)).sum())
        # Exact integer root-sign isolation: at a>=1, Delta Q = C2(a-1)-q1
        # is nondecreasing. Once Q and Delta Q are nonnegative, the entire
        # infinite tail is safe. Evaluate V exactly everywhere Q can be <0.
        active=np.arange(len(T))
        while len(active):
            n=a[active]
            q=C3(n-1)-n*q1[active]+q0[active]
            v=n**3-n*v1[active]+v0[active]
            hits=(q<0)&(v>0)
            counts["big negative relaxation candidates"]+=int(hits.sum())
            counts["Q negative but V nonpositive"]+=int(((q<0)&(v<=0)).sum())
            counts["big equality at lower bound"]+=int(((q==0)&(v>0)&(n==lower[active])).sum())
            if hits.any():
                for j in np.flatnonzero(hits)[:6]:
                    i=active[j]
                    examples.append((int(n[j]),T[i].tolist(),int(v[j]),int(q[j])))
                examples=sorted(examples,key=lambda t:(t[0],t[3],t[1]))[:8]
            more=(q<0)|(C2(n-1)<q1[active])
            active=active[more]
            a[active]+=1
    print(label,dict(counts),"unverified candidates (a; b[0:8],path excess[0:3]; V,Q):",examples,flush=True)

search("all 0..2 cycle weights, 0..4 path excesses",
       batches((b+d for b in product(range(3),repeat=8) for d in product(range(5),repeat=3)),4096))
rng=np.random.default_rng(411)
def draws():
    for _ in range(48):
        T=rng.integers(0,26,size=(4096,11))
        T*=rng.integers(0,5,size=(4096,11)) < rng.integers(1,6,size=(4096,1))
        yield T
search("asymmetric samples with heights through 25",draws())
```
