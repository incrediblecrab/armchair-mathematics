```python
from itertools import permutations
from collections import Counter
from time import monotonic
import numpy as np

# First profile's only unresolved orbit: discard the two isolated heavy
# vertices and the outside vertex. Rank deficits within the remaining cube.
H = (0, 1, 2, 4, 3, 5, 6, 7)
pending = set(permutations(range(8), 3))
resolved = Counter()
first_example = None
for m in (8, 16):
    h = 7*m//8
    g = np.indices((h+1,)*4, dtype=np.int16).reshape(4, -1)
    b = [(-sum(g[j] for j,v in enumerate(H[4:]) if (v>>i)&1)) % m
         for i in range(3)]
    o = 5*m - g.sum(axis=0) - sum(b)
    rows = np.column_stack((o, *b, *g))
    rows = rows[(rows.min(axis=1)>=0) & (rows.max(axis=1)<=h)]
    for t in sorted(pending):
        i,j,k = t
        good = ((rows[:,i]<=m//2) & (rows[:,j]<=3*m//4) &
                (rows[:,k]<=13*m//16))
        if good.any():
            row = tuple(map(int, rows[good.argmax()]))
            assert sum(row)==5*m and all(sum(x for v,x in zip(H,row) if v>>a&1)%m==0 for a in range(3))
            pending.remove(t)
            resolved[m] += 1
            if first_example is None:
                first_example = (H,t,m,row)
print("Exceptional cube: ordered top-three deficit rankings covered:",dict(resolved),
      "unresolved:",sorted(pending)[:20],"example:",first_example,flush=True)
# d_i <= (q/2-6)/i, so caps at ranks 1,2,3,4+ are respectively
# at least q/2, 3q/4, 13q/16, 7q/8. Scale these witnesses by q/m.

# Singleton profile. Generate one representative per S5 orbit: the
# lexicographically largest decreasing vertex list has canonical prefixes.
basis = {1,2,4,8,16}
pool = sorted(set(range(32))-basis, reverse=True)
maps = [tuple(sum(((v>>i)&1)<<p[i] for i in range(5)) for v in range(32))
        for p in permutations(range(5))]
images = np.array([[1<<p[v] for p in maps] for v in range(32)],dtype=np.uint32)
def reps(pre, start, ims, ident, parity):
    if len(pre)==10:
        yield pre, 120//int(np.count_nonzero(ims==ident)), parity
        return
    for ix in range(start,len(pool)-(10-len(pre))+1):
        v=pool[ix]
        ni=ident|(1<<v)
        a=ims|images[v]
        if int(a.max())==ni:
            yield from reps(pre+(v,),ix+1,a,ni,parity^v)

P = sum(1<<(4*i) for i in range(5))
pack = np.array([sum(((v>>i)&1)<<(4*i) for i in range(5)) for v in range(32)],dtype=np.int32)
select = np.array([[(e>>i)&1 for i in range(5)] for e in range(32)],dtype=np.int32)
size5 = select.sum(axis=1).astype(np.int32)
size = (size5[:,None]+size5).ravel()
pc = np.array([a.bit_count() for a in range(P+1)],dtype=np.int8)
stats, labeled = Counter(), Counter()
hard = []
sample = {}
start=monotonic()
complete=True
all_classes=all_labeled=0
for H,w,odd in reps((),0,np.zeros(120,dtype=np.uint32),0,0):
    all_classes+=1
    all_labeled+=w
    if not odd:
        continue
    h=pack[list(H)]
    tot=((select@h[:5])[:,None]+(select@h[5:])).ravel()
    par=tot&P
    # At q=2 the chosen singleton subset is uniquely forced by E's parity.
    ok=(size+pc[par]==10)
    if not ok.any():
        cat="q2 candidate"
    else:
        carry=(tot[ok]+par[ok])//2
        # If carry is the sum of five heavy vertices F, it self-loops.
        # Equivalently use E once, its forced singletons once, and F q-2 times.
        fs=np.sort(tot[size==5])
        ix=np.searchsorted(fs,carry)
        if np.any(fs[np.minimum(ix,len(fs)-1)]==carry):
            cat="q2 self-loop"
        else:
            # Heavy-only q=4: E is the low digit, F the high digit.
            # E must have even coordinates, and F's parity is forced.
            low=(par==0)&(size%2==0)
            want=((((tot[low]//2)&P)<<4) | ((20-size[low])//2))
            have=(par<<4)|size
            cat="q4 heavy only" if np.isin(want,have).any() else "needs automaton"
    stats[cat]+=1
    labeled[cat]+=w
    sample.setdefault(cat,H)
    if cat in ("needs automaton","q2 candidate") and len(hard)<25:
        hard.append(H)
    if all_classes%500==0 and monotonic()-start>210:
        complete=False
        break
print("Singleton scan complete:",complete,"orbits and labeled supports before odd filter:",all_classes,all_labeled)
print("Odd-incidence orbits:",dict(stats),"labeled:",dict(labeled))
print("Representatives:",sample)
print("First unresolved:",hard)
```
