```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
import numpy as np

# Can the full affine-orbit exclusion be sharpened to the actual squared
# ratio of the original gate (center weight 28/27, peripheral weights 1)?
T = F(925, 1024)
D = 2520
v = (7,3,3,3,2,2,2,1,1,1)

def rot(c):
    return c[:1] + sum((c[i+1:i+3]+c[i:i+1] for i in (1,4,7)), ())

def profiles():
    for k in range(1,11):
        for ids in combinations_with_replacement(range(10),k):
            c = tuple(ids.count(i) for i in range(10))
            if c > min(rot(c),rot(rot(c))) or c[0] > 1: continue
            if sum(v[i] for i in ids) <= 15: continue  # ratio² ≤ 225/256
            h,m,l = c[1:4],c[4:7],c[7:]
            if any(h[j]>3 or c[0]+m[j]>3 or c[0]+h[j]+m[j]>4 or
                   c[0]+h[j]+m[j]+m[(j+1)%3]+l[j]>6 for j in range(3)): continue
            yield c

def certrows(c):
    rows = []
    for j in range(3):
        q = (j+1)%3
        f = [i for i in (0,1+j,4+j,4+q,7+j) if c[i]]
        k = sum(c[i] for i in f)
        if not k: continue
        for omit in ([-1] if k%2 else f):
            r = [0]*10
            for i in f:
                r[i] = D - (D//c[i] if i == omit else 0)
            i = 1+q
            if c[i]: r[i] = D - (D//c[i] if c[i]%2 else 0)
            rows.append(tuple(r))
    return list(dict.fromkeys(rows))

# The FW iteration only proposes integer mixtures. Verify every successful
# bound by exact arithmetic; retain and print *all* outstanding profiles.
P = list(profiles())
ident = (1,3,3,3,0,0,0,0,0,0)
assert ident in P
P.remove(ident)
# Mix three rows: all include o, and each covers 2/3 of the H coordinates
# in each of two consecutive triples. Peripheral inclusion is thus 4/9.
assert (F(49) + 9*9/F(4,9))/256 == T
bad = []
success = Counter()
for start in range(0,len(P),256):
    cs = P[start:start+256]
    rs = [certrows(c) for c in cs]
    L = max(map(len,rs))
    R = np.array([r+[r[-1]]*(L-len(r)) for r in rs], dtype=np.int64)
    C = np.array(cs) * np.array(v)**2
    marg = R.sum(axis=1)
    mult = L
    pend = np.arange(len(cs))
    for it in range(601):
        if not len(pend): break
        m = marg[pend]
        okpos = ((C[pend]==0)|(m>0)).all(axis=1)
        vals = mult*D*(C[pend]/np.maximum(m,1)).sum(axis=1)
        ok = okpos & (vals <= float(256*T)+1e-10)
        for a in pend[ok]:
            s = sum(F(int(x)*mult*D,int(y)) for x,y in zip(C[a],marg[a]) if x)
            assert s <= 256*T
            success[it] += 1
        pend = pend[~ok]
        if not len(pend): break
        score = C[pend]/np.maximum(marg[pend],1)**2
        pick = np.einsum('brd,bd->br',R[pend],score).argmax(axis=1)
        marg[pend] += R[pend,pick,:]
        mult += 1
    for a in pend:
        s = sum(F(int(x)*mult*D,int(y)) for x,y in zip(C[a],marg[a]) if x)/256
        bad.append((s,cs[a]))
print("profiles exact at or below target:",sum(success.values())+1,
      "out of",len(P)+1,"last success iteration",max(success))
print("unresolved by arity:",sorted(Counter(sum(c) for _,c in bad).items()))
for s,c in sorted(bad,reverse=True)[:30]:
    print(c,round(float(s),8))
```
