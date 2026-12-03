```python
from collections import defaultdict, Counter
import numpy as np
import sympy as sp

def cubic5():
    W = np.array([[(-1)**((u&x).bit_count()) for u in range(16)] for x in range(16)],dtype=np.int16)
    bits = (np.arange(65536,dtype=np.int32)[:,None] >> np.arange(16)) & 1
    v = (2*bits-1).astype(np.int16) @ W
    groups = defaultdict(list)
    for row in v[v[:,15]==0]:
        groups[tuple(row[[7,11,13,14]])].append(row)
    proj = np.zeros((32,9),dtype=np.int32)
    triples = [u for u in range(32) if u.bit_count()==3]
    coords = [[u for u in range(32) if u>>i&1] for i in range(5)]
    for u in range(32):
        k = u.bit_count()
        if k<=3:
            proj[u,k] = 1
            for i in range(5):
                if u>>i&1:
                    proj[u,4+i] = 65**(k-1)
    profiles = set()
    for group in groups.values():
        t = np.array(group)
        for block in np.array_split(t,(len(t)+31)//32):
            a,b = block[:,None,:],t[None,:,:]
            w = np.concatenate((a+b,a-b),axis=2).reshape(-1,32)
            keep = (w[:,triples]!=0).any(1)
            for masks in coords:
                keep &= (w[:,masks]!=0).any(1)
            w = w[keep]
            assert not (w%8).any()
            p = (w//8) @ proj
            p[:,4:] = np.sort(abs(p[:,4:]),axis=1)
            profiles.update(tuple(map(int,r)) for r in np.unique(p,axis=0))
    def unpack(x):
        a = (x+32)%65-32
        x = (x-a)//65
        b = (x+32)%65-32
        return (a,b,(x-b)//65)
    d = defaultdict(list)
    for r in sorted(profiles):
        hs = tuple(unpack(x) for x in r[4:])
        d[r[:4]].append((hs,sum(abs(b)+2*abs(c) for a,b,c in hs)))
    return d

data = cubic5()
assert (len(data),sum(map(len,data.values())))==(90,1536)
m = sp.Symbol("m")
X = sp.Poly(m,m)
D = 2**38
B = 4*D*D
def ceildiv(a,b):
    return -((-a)//b)
def image(g,l,r):
    a,b,c,d = g
    # floor of D*G(l/D), then a Lipschitz enclosure for D*G([l/D,r/D])
    y = (a*D**3+b*l*D**2+c*l*l*D+d*l**3)//(4*D**2)
    e = ceildiv((abs(b)+2*abs(c)+3*abs(d))*(r-l),4)
    return max(-D,y-e),min(D,y+1+e)
def maxgain(g,l,r):
    assert -D<=l<=r<=D
    lo = hi = 0
    winner = None
    d2 = D*D
    dl = D*l
    l2 = l*l
    for hs,lip in data[g]:
        v = sum(abs(a*d2+b*dl+c*l2) for a,b,c in hs)
        e = D*(r-l)*lip
        if winner is None or v-e>lo:
            lo,winner = max(0,v-e),hs
        hi = max(hi,v+e)
    return lo,hi,winner
counts = Counter()
best = {}
upper = Counter()
hits = []
def check(g,h,l,r,kind):
    y,z = image(g,l,r)
    a,b,u = maxgain(g,l,r)
    c,d,v = maxgain(h,y,z)
    lb,ub = a*c,b*d
    if kind not in best or lb>best[kind][0]:
        best[kind] = lb,(g,h,u,v,l,r)
    upper[kind] = max(upper[kind],ub)
    if ub>=3*B**2:
        hits.append((kind,lb>3*B**2,g,h,u,v,l,r))
    counts[kind+"_intervals"] += 1

for g in data:
    Z = sp.Poly.from_list(list(reversed(g)),gens=m)
    Z2,Z3 = Z**2,Z**3
    for h in data:
        a,b,c,d = h
        q = d*Z3+4*c*Z2+16*b*Z+64*a-256*X
        if q.is_zero:
            counts["identity_mean_pairs"] += 1
            counts["identity_profile_pairs"] += len(data[g])*len(data[h])
            for l in range(-D,D,D//1024):
                check(g,h,l,l+D//1024,"identity")
            continue
        for (u,v),mult in q.intervals(eps=sp.Rational(1,D),inf=-1,sup=1):
            if u==v and abs(u)==1:
                counts["boundary_mean_roots"] += 1
                continue
            l,r = int(sp.floor(u*D)),int(sp.ceiling(v*D))
            check(g,h,l,r,"isolated")
            counts["isolated_profile_roots"] += len(data[g])*len(data[h])
print("ordered mean pairs, ordered profile pairs:",len(data)**2,sum(map(len,data.values()))**2)
print("counts:",dict(counts))
print("intervals not excluded, first 3:",len(hits),hits[:3])
for k in best:
    print(k,"absolute gain maximum bracket in millionths:",
          best[k][0]*10**6//B**2,ceildiv(upper[k]*10**6,B**2))
    print("witness: 4G,4H, inner/outer partials times four, first bias endpoints over",D,":",best[k][1])
```
