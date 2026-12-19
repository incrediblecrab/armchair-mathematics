```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import numpy as np

@lru_cache(None)
def triang(P):
    if len(P) < 3:
        return ((),)
    return tuple(a+b+((P[0],P[j],P[-1]),)
                 for j in range(1,len(P)-1)
                 for a in triang(P[:j+1]) for b in triang(P[j:]))

@lru_cache(None)
def words(n):
    if n == 0:
        return ((),)
    return tuple(w+(i,) for w in words(n-1)
                 for i in range(min(4,max(w,default=-1)+2)))

W = words(6)
proper = [all(x!=y for x,y in zip(w,w[1:])) for w in W]
path = {(i,i+1) for i in range(5)}
pc = np.array([x.bit_count() for x in range(16)],np.uint8)
levels = [[s for s in range(64) if s.bit_count()==k] for k in range(7)]

def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in combinations(f,2)}

@lru_cache(None)
def base(n):
    w = words(n)
    C = np.array(w,np.uint8)
    cuts = [i for i in range(len(w)) if not i or w[i][:6]!=w[i-1][:6]]
    assert [w[i][:6] for i in cuts] == list(W)
    return C,1<<C,cuts+[len(w)]

@lru_cache(None)
def rainbow(n,f):
    a,b,c = base(n)[0][:,f].T
    return ((a!=b)&(a!=c)&(b!=c)).astype(np.uint16)

@lru_cache(None)
def deficient(n,nb):
    return (pc[np.bitwise_or.reduce(base(n)[1][:,nb],axis=1)]
            < min(3,len(nb))).astype(np.uint16)

@lru_cache(None)
def specs(t):
    m = 1<<t
    one = (1<<m)-1
    sub = [1]
    for i in range(t):
        sub += [s | (s << (1<<i)) for s in sub]
    has = [sum(1<<s for s in range(m) if s>>i&1) for i in range(t)]
    return one,sub,has

hist = Counter()
population = Counter()
best = None

def audit(a,b,n,types):
    global best
    fs = a+b
    E = edges(fs)
    t = len(fs)
    one,sub,has = specs(t)
    C,_,cuts = base(n)
    r = np.zeros(len(C),np.uint16)
    d = np.zeros(len(C),np.uint16)
    repair = [one]
    for i,f in enumerate(fs):
        r |= rainbow(n,tuple(sorted(f))) << i
    for v in range(n):
        nb = tuple(sorted(y if v==x else x for x,y in E if v in (x,y)))
        d |= deficient(n,nb) << v
        hit = 0
        for i,f in enumerate(fs):
            if v in f:
                hit |= has[i]
        repair += [m & hit for m in repair]
    r,d = r.tolist(),d.tolist()
    any_joint = any_proper = 0
    for h,(lo,hi) in enumerate(zip(cuts,cuts[1:])):
        cases = [(sub[r[k]] & repair[d[k] & ~63], d[k] & 63) for k in range(lo,hi)]
        def feasible(S):
            z = 0
            for choices,fail in cases:
                z |= choices & repair[fail & S]
            return z
        joint = feasible(63)
        any_joint |= joint
        if proper[h]:
            any_proper |= joint
        rem = feasible(0) & ~joint
        population['common-but-not-joint word/specification cases'] += rem.bit_count()
        for k in range(1,7):
            if not rem:
                break
            before = rem
            for S in levels[k]:
                rem &= feasible(S)
                if not rem:
                    break
            removed = before ^ rem
            if removed:
                hist[k,proper[h]] += removed.bit_count()
                if k>=3 and (best is None or k>=best[0][0]):
                    # Prefer a proper failed word, then a smaller explicit graph.
                    while removed:
                        bit = removed & -removed
                        m = bit.bit_length()-1
                        key = (k,proper[h],-n-m.bit_count(),-m.bit_count())
                        if best is None or key>best[0]:
                            possible = [s for s in range(64) if feasible(s)&bit]
                            maximal = [s for s in possible if not any(
                                s!=u and s&u==s for u in possible)]
                            best = key,types,a,b,m,W[h],maximal
                        removed ^= bit
            assert k<6 or not rem
    population['core pairs'] += 1
    population['guard specifications'] += 1<<t
    population['no proper-path solution'] += (one ^ any_proper).bit_count()
    if any_joint != one:
        bit = (one^any_joint) & -(one^any_joint)
        print("Candidate for independent verification:",types,a,b,bit.bit_length()-1,flush=True)
        raise SystemExit

for p,q in [(6,7),(7,7),(6,8)]:
    A,B = triang(tuple(range(p))),triang(tuple(range(q)))
    for i,a in enumerate(A):
        ea = edges(a)
        for j,b0 in enumerate(B):
            if p==q and j<i:
                continue
            b = tuple(tuple(x if x<6 else x+p-6 for x in f) for f in b0)
            if ea & edges(b) == path:
                audit(a,b,p+q-6,(p,q))
    print("Completed",p,q,"cumulative",dict(population),flush=True)

print("Minimum number k of jointly impossible path stars; counts (improper, proper) by k:",
      [(k,hist[k,False],hist[k,True]) for k in range(1,7)])
key,types,a,b,m,w,maximal = best
print("Highest-order example: half sizes",types,"faces",a,b,
      "guards at concatenated face indices",[i for i in range(len(a+b)) if m>>i&1],
      "word",w,"minimum obstruction size",key[0],"maximal pass masks",maximal)

# Independent count, retaining multiplicities and assigning guards ALL four
# colors rather than just the missing color. Use fixed path colors, no symmetry
# reduction on any remaining vertex, and test the actual open neighborhoods.
from itertools import product
fs = a+b
n = sum(types)-6
real = []
nv = n
for i,f in enumerate(fs):
    if (m>>i)&1:
        real.extend((u,v,nv) for u,v in combinations(f,2))
        nv += 1
    else:
        real.append(f)
E = edges(real)
N = [sorted(v if u==k else u for u,v in E if k in (u,v)) for k in range(nv)]
def fixed_count(w):
    counts = np.zeros(64,np.int64)
    for lo in range(0,4**(nv-6),65536):
        ids = np.arange(lo,min(lo+65536,4**(nv-6)),dtype=np.uint64)
        cols = [np.full(len(ids),1<<c,np.uint8) for c in w]
        cols += [(1 << ((ids>>(2*j))&3).astype(np.uint8)) for j in range(nv-6)]
        ok = np.ones(len(ids),bool)
        mask = np.zeros(len(ids),np.uint8)
        for v,nb in enumerate(N):
            good = pc[np.bitwise_or.reduce([cols[u] for u in nb],axis=0)] >= min(3,len(nb))
            if v<6:
                mask |= good.astype(np.uint8)<<v
            else:
                ok &= good
        counts += np.bincount(mask[ok],minlength=64)
    return counts

c = fixed_count(w)
assert set(maximal) == {s for s in range(64) if c[s] and
                        not any(c[u] and u!=s and u&s==s for u in range(64))}
print("Exact pass-mask histogram at failed word:",{i:int(v) for i,v in enumerate(c) if v})
if nv<=15:
    total = num = 0
    for ww in W:
        k = len(set(ww))
        mul = (1,4,12,24,24)[k]
        x = int(fixed_count(ww)[63])
        total += mul*x
        num += x>0
    print("Same glued graph, unrestricted valid maps:",total,"surviving path-word orbits:",num)
```
