```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import reduce
from operator import or_
from math import gcd, isqrt
from hashlib import sha256
import numpy as np

def mask(I):
    return sum(1 << i for i in set(I))
def inds(m):
    return tuple(i for i in range(57) if int(m) >> i & 1)
def digest(x):
    return sha256(np.sort(x).astype("<u8").tobytes()).hexdigest()
def contained(x,m):
    m = np.uint64(m)
    return (x & m) == m
def counts(x):
    if hasattr(np, "bitwise_count"):
        return np.bitwise_count(x)
    x = x - ((x >> 1) & np.uint64(0x5555555555555555))
    x = (x & np.uint64(0x3333333333333333)) + ((x >> 2) & np.uint64(0x3333333333333333))
    return (((x + (x >> 4)) & np.uint64(0x0f0f0f0f0f0f0f0f)) * np.uint64(0x0101010101010101)) >> 56
def placements(S):
    D = max(S)
    return {mask(t+k*i for i in R) for k in range(1,56//D+1)
            for R in (S,[D-i for i in S]) for t in range(57-k*D)}
def anyof(x,ws):
    y = np.zeros(len(x),dtype=bool)
    for w in ws:
        y |= contained(x,w)
    return y

bench = (0,1,2,5,7,12,15,22,26,35,40,51)
other = sorted(set(range(57))-set(bench))
parts = []
for k in (10,11,12):
    a = np.array([mask(S) for S in combinations(bench,k)],dtype="uint64")
    b = np.array([mask(S) for S in combinations(other,13-k)],dtype="uint64")
    parts.append((a[:,None] | b).ravel())
x = np.concatenate(parts)
assert len(x) == 948465
for d in range(1,19):
    x = x[(x & (x>>d) & (x>>(2*d)) & (x>>(3*d)))==0]
print("original four-AP survivors:",len(x))

extra = set()
for n,L in enumerate((7,12,15,22,26,35,40,51),start=5):
    for d in range(1,56//(n-1)+1):
        for t in range(57-(n-1)*d):
            w = mask(range(t,min(t+L*d,57),d))
            if t+(L-1)*d<=56:
                x = x[counts(x & np.uint64(w)) < n]
            elif t<d:
                extra.add((n,w))
unc = x
for n,w in sorted(extra):
    x = x[counts(x & np.uint64(w)) < n]
old = [(1,2,31,53,55),(1,11,12,23,24),(2,24,26,53,55),(3,22,25,51,54),
       (1,3,13,53,54),(1,23,41,52,54),(1,2,12,53,55),(1,11,30,41,52)]
oldp = set.union(*(placements((0,*s)) for s in old))
assert len(oldp)==124
pool_hash = "455d66388d200bcc81f549f16c75c5e2bb8bcd3ec69e9db5a54ed915176f6c7a"
for tag,z in (("complete windows",unc),("incl clipped",x)):
    P = z[~anyof(z,oldp)]
    print(tag,"before/after old:",len(z),len(P),digest(P),flush=True)
    if digest(P)==pool_hash:
        break

rows = [
((2,13,18,31,53),(19,23)), ((2,13,18,41,53),(19,29,31)),
((2,13,27,41,53),(19,29,31)), ((2,13,31,41,53),(19,23)),
((2,13,18,48,53),(19,29,31)), ((1,12,22,51,53),(19,23)),
((1,22,35,40,53),(19,23,29)), ((2,13,18,31,52),(19,23)),
((2,13,31,46,53),(19,)), ((2,27,38,41,53),(23,29,31)),
((1,12,15,51,53),(23,31)), ((1,12,17,30,51),(19,23,31)),
((2,18,27,31,51),(19,)), ((5,22,35,40,53),(19,23,29)),
((2,27,31,48,53),(19,)), ((1,12,37,40,52),(19,23,29,31))]
bad = {}
for p in (19,23,29,31):
    qr = {j*j%p for j in range(1,p)}
    fits = np.zeros(len(P),dtype=bool)
    for t in range(p):
        for pos in (False,True):
            reject = mask(i for i in range(57) if (i+t)%p and (((i+t)%p in qr)!=pos))
            fits |= (P & np.uint64(reject)) == 0
    bad[p] = ~fits
removed = np.zeros(len(P),dtype=bool)
marg = []
for S, primes in rows:
    new = anyof(P,placements((0,*S))) & reduce(or_, (bad[p] for p in primes)) & ~removed
    marg.append(int(new.sum()))
    removed |= new
R = P[~removed]
print("prior marginal removals:",marg,"excluded digest:",digest(P[removed]))
print("remaining:",len(R),digest(R),flush=True)

# Regenerate in this run; on a nondegenerate line no two pairs share an index.
pts = sorted((i+j,i*j,i,j) for j in range(57) for i in range(j+1))
lines = {}
for k,(s,t,i,j) in enumerate(pts):
    groups = defaultdict(list)
    for z,w,l,r in pts[k+1:]:
        if z==s or i in (l,r) or j in (l,r):
            continue
        u,v=w-t,z-s
        g=gcd(u,v)
        groups[u//g,v//g].append((z,l,r))
    for (u,v),hs in groups.items():
        key=(u,v,v*t-u*s)
        if len(hs)>=3 and key not in lines:
            lines[key]=[(s,i,j)]+hs

def exc(I,u,v):
    z=[v*i-u for i in I if v*i!=u]
    return not z or all(z[0]*h>=0 and isqrt(z[0]*h)**2==z[0]*h for h in z)

base,free={},{}
for (u,v,c),ps in lines.items():
    pairs={s:(i,j) for s,i,j in ps}
    for s,z in combinations(pairs,2):
        d=z-s
        if s+2*d not in pairs or s+3*d not in pairs:
            continue
        pp=tuple(pairs[s+k*d] for k in range(4))
        for require_diag,cert in ((True,base),(False,free)):
            I=sorted({h for i,j in pp if require_diag or i!=j for h in (i,j)})
            if not exc(I,u,v):
                cert.setdefault(mask(I),(u,v,c,s,d,pp))
assert len(base)==522
ctrl=mask((0,3,7,15,21,30,35,39))
print("control witness:",base[ctrl])
print("free-diagonal unions by size:",sorted(Counter(m.bit_count() for m in free).items()))

for name,Z in (("prior",P),("latest survivors",R)):
    print(name,"control:",int(contained(Z,ctrl).sum()))
    prev=np.zeros(len(Z),dtype=bool)
    for tag,cert in (("base",base),("diagonals need not hit",free)):
        hit=np.zeros(len(Z),dtype=bool)
        scores=[]
        for w,proof in cert.items():
            h=contained(Z,w)
            if h.any():
                scores.append((int(h.sum()),w,int(Z[np.flatnonzero(h)[0]])))
                hit |= h
        print(tag,"active/covered/incremental:",len(scores),int(hit.sum()),int((hit&~prev).sum()),
              "covered digest:",digest(Z[hit]))
        for n,w,H in sorted(scores,reverse=True)[:3]:
            print("count, union, witness (u,v,c,s,d,pairs), sample:",n,inds(w),cert[w],inds(H))
        prev |= hit
```
