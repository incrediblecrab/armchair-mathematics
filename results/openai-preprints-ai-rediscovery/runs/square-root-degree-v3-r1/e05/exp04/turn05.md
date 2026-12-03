```python
from collections import defaultdict, Counter
from itertools import product
from math import comb, lcm
import numpy as np

# Certify a one-step bound, so the two-cycle search also covers longer cycles:
# A^4 <= lambda^4 d^2 ((1-G^2)/(1-m^2))^3.
W = np.array([[(-1)**((u&x).bit_count()) for u in range(16)] for x in range(16)],dtype=np.int16)
bits = (np.arange(65536,dtype=np.int32)[:,None]>>np.arange(16))&1
v = (2*bits-1).astype(np.int16)@W
groups = defaultdict(list)
for row in v[v[:,15]==0]:
    groups[tuple(row[[7,11,13,14]])].append(row)
masks = [[u for u in range(32) if u.bit_count()==k] for k in range(4)]
coords = [[u for u in range(32) if u>>i&1] for i in range(5)]
proj = np.zeros((32,9),dtype=np.int32)
for k in range(4):
    for u in masks[k]:
        proj[u,k] = 1
        for i in range(5):
            if u>>i&1: proj[u,4+i] = 65**(k-1)
def unpack(x):
    a = (x+32)%65-32
    x = (x-a)//65
    b = (x+32)%65-32
    return (a,b,(x-b)//65)

profiles = defaultdict(set)
tables = Counter()
for group in groups.values():
    t = np.array(group)
    for block in np.array_split(t,(len(t)+31)//32):
        a,b = block[:,None,:],t[None,:,:]
        w = np.concatenate((a+b,a-b),axis=2).reshape(-1,32)
        assert not (w%8).any()
        p = (w//8)@proj
        p[:,4:] = np.sort(abs(p[:,4:]),axis=1)
        n = sum((w[:,u]!=0).any(1).astype(np.int16) for u in coords)
        d = np.maximum.reduce([k*(w[:,masks[k]]!=0).any(1) for k in range(4)])
        rows,counts = np.unique(np.column_stack((n,d,p)),axis=0,return_counts=True)
        for row,count in zip(rows,counts):
            n,d,*r = map(int,row)
            tables[n,d] += int(count)
            if d:
                profiles[n,d].add((tuple(r[:4]),tuple(unpack(x) for x in r[4:] if x)))

word = 0xe0ecea7f01a8c8f8
v = [2*((word>>x)&1)-1 for x in range(64)]
w = [sum(v[x]*(-1)**((x&u).bit_count()) for x in range(64)) for u in range(64)]
assert all(c%16==0 for c in w)
for f in range(64):
    for e in (-1,1):
        g,hs = [0]*4,[[0]*3 for _ in range(6)]
        for u,c in enumerate(w):
            if c:
                c = (c//16)*e*(-1)**((f&u).bit_count())
                k = u.bit_count()
                g[k] += c
                for i in range(6):
                    if u>>i&1: hs[i][k-1] += c
        profiles[6,3].add((tuple(g),tuple(sorted(min(tuple(h),tuple(-x for x in h)) for h in hs))))

def pmul(p,q):
    r = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j] += x*y
    return r
def ratio(g):
    # R=(16-g^2)/(1-m^2) is integral; g=4G.
    r = [-t for t in pmul(g,g)]
    r[0] += 16
    for i in range(2,len(r)): r[i] += r[i-2]
    assert r[-2:]==[0,0]
    return tuple(r[:-2])
def canonical(p):
    z = tuple(p)
    return min(z,tuple(-x for x in z))
def objectives(hs):
    s = {(0,0,0)}
    for h in hs:
        s = {canonical(tuple(a+e*b for a,b in zip(u,h))) for u in s for e in (-1,1)}
    return s
checks = defaultdict(set)
for nd,ps in profiles.items():
    for g,hs in ps:
        r = ratio(g)
        for h in objectives(hs):
            checks[nd].add((r,h))

N = 12
common = lcm(*(comb(N,k) for k in range(N+1)))
weights = [[common//comb(N,i)*comb(k,i) for i in range(k+1)] for k in range(N+1)]
def certify(b,depth=0):
    if min(b)>=0: return depth
    if b[0]<0 or b[-1]<0 or depth>=20: return -1
    l,r = [],[]
    for k in range(N+1):
        l.append(b[0]<<(N-k))
        r.append(b[-1]<<(N-k))
        b = [x+y for x,y in zip(b,b[1:])]
    a = certify(l,depth+1)
    if a<0: return -1
    z = certify(r[::-1],depth+1)
    return -1 if z<0 else max(a,z)
cache = {}
def test(d,r,h,p,q):
    key = d,r,h,p,q
    if key not in cache:
        r3 = pmul(pmul(r,r),r)
        h2 = pmul(h,h)
        h4 = pmul(h2,h2)
        c = [x*p**4*d*d for x in r3]
        for j,x in enumerate(h4): c[j] -= 16*q**4*x
        assert len(c)==N+1
        results = []
        for e in (1,-1):
            t = [a*e**i for i,a in enumerate(c)]
            results.append(certify([sum(x*y for x,y in zip(row,t)) for row in weights]))
        cache[key] = -1 if min(results)<0 else max(results)
    return cache[key]
for (n,d),pairs in sorted(checks.items()):
    lam = (1,1) if d==1 else (15,16)
    res = [test(d,r,h,*lam) for r,h in pairs]
    fail = [(r,h) for r,h in pairs if test(d,r,h,*lam)<0]
    unproved = [(r,h) for r,h in fail if test(d,r,h,1,1)<0]
    print("n,d",n,d,"tables",tables[n,d] if n<6 else 128,"profiles",len(profiles[n,d]),
          "polynomials",len(pairs),"lambda",lam,"max split depth",max(res),
          "failures",len(fail),"still unproved at lambda=1",len(unproved),unproved[:1])
```
