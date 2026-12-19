```python
from itertools import combinations_with_replacement as cwr
from collections import Counter, defaultdict
import numpy as np

pts = [(i % 3, i // 3) for i in range(9)]
perms = [tuple((a+x*u+y*s)%3 + 3*((b+x*v+y*t)%3) for x,y in pts)
         for a,b in pts for u,v in pts for s,t in pts if (u*t-v*s)%3]
anchors = defaultdict(list)
for p in perms:
    anchors[p[:2]].append(p)

def hist(pre=(), left=23):
    i = len(pre)
    if i == 9:
        if left == 0 and not any(
            tuple(pre[k] for k in p) > pre
            for a in range(9) for b in range(9)
            if a != b and (pre[a],pre[b]) == pre[:2] for p in anchors[a,b]
        ):
            yield pre
        return
    cap = 8 if not i else pre[0] if i == 1 else pre[1] if i <= 3 else pre[3]
    for v in range(min(left,cap),-1,-1):
        if left-v <= (8-i)*(v if i in (0,1,3) else cap):
            yield from hist(pre+(v,),left-v)

H = list(hist())
assert len(H) == 12591
F = []
for start in range(0,len(H),512):
    h = np.array(H[start:start+512], dtype=np.int16)
    d = np.zeros((len(h),9,9), dtype=np.int16)
    d[:,0,0] = 1
    for j,(a,b) in enumerate(pts):
        for k in range(1,9):
            m = h[:,j] >= k
            if not m.any(): break
            v = d[m]
            w = v.copy()
            w[:,1:,:] += a*v[:,:-1,:]
            w[:,:,1:] += b*v[:,:,:-1]
            d[m] = w%3
    F.extend(zip(d[:,7,8].tolist(),d[:,8,7].tolist(),d[:,8,8].tolist()))

# A seven-block zero packing modulo 3 forces an actual zero at every
# lift: divide the seven tagged block sums by 3 and use D(C3^3)=7.
unit = [1<<(5*i) for i in range(9)]
def spatial(t):
    return sum(i%3 for i in t)%3 + 3*(sum(i//3 for i in t)%3)
def enc(t):
    return sum(unit[i] for i in t)
neg = [(-a)%3 + 3*((-b)%3) for a,b in pts]
triples = [enc(t) for t in cwr(range(9),3) if spatial(t)==0]
D = [{0}]
for k in range(1,8):
    D.append({d+t for d in D[-1] for t in triples})
indecomp6 = [enc(t) for t in cwr(range(9),6) if spatial(t)==0 and enc(t) not in D[2]]
r2 = defaultdict(list)
r5 = defaultdict(list)
for t in cwr(range(9),2):
    r2[spatial(t)].append((enc(t),sum(1<<neg[i] for i in set(t))))
for t in cwr(range(9),5):
    q = {neg[i] for i in t} | {neg[spatial(t[:k]+t[k+1:])] for k in range(5)}
    r5[spatial(t)].append((enc(t),sum(1<<i for i in q)))

counts = Counter()
by_size = defaultdict(Counter)
small_constant = Counter()
examples = {}
for h,(u,v,w) in zip(H,F):
    allowed = sum(1<<i for i,(a,b) in enumerate(pts) if (a*u+b*v+2*w)%3==1)
    if not allowed: continue
    typ = 'linear' if u or v else 'constant'
    counts[typ,'initial'] += 1
    E = sum(n*e for n,e in zip(h,unit))
    total = spatial(tuple(i for i,n in enumerate(h) for _ in range(n)))
    if any(E-r in D[7] for r,_ in r2[total]):
        counts[typ,'7 pure triples'] += 1
        continue
    counts[typ,'pure survivors'] += 1
    # In 23 pairs + one quadruple: a zero mod 3 using the quadruple
    # needs 1 or 4 ordinary pairs if there are six other zero blocks.
    # Those six are all triples, or five triples and a zero sextuple.
    for r,mask in r5[total]:
        if mask & allowed and E-r in D[6]:
            allowed &= ~mask
            if not allowed: break
    if allowed:
        for r,mask in r2[total]:
            if mask & allowed and any(E-r-s in D[5] for s in indecomp6):
                allowed &= ~mask
                if not allowed: break
    by_size[typ][allowed.bit_count()] += 1
    if allowed:
        counts[typ,'one-quad survivors'] += 1
        examples.setdefault((typ,allowed.bit_count()),(h,[i for i in range(9) if allowed>>i&1]))
        if typ=='constant' and sum(n>0 for n in h)<=7:
            small_constant[sum(n>0 for n in h)] += 1
print("distinct exact k-triple cores:", [len(d) for d in D])
print("indecomposable zero sextuple histograms:",len(indecomp6))
print("affine class counts:",dict(counts))
print("allowed quadruple sum cardinalities after lifting obstruction:",
      {k:dict(sorted(v.items())) for k,v in by_size.items()})
print("constant survivors with support <=7:",dict(small_constant))
print("examples (histogram, allowed quadruple sums):",examples)
```
