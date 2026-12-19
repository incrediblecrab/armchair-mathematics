```python
from itertools import combinations_with_replacement
from collections import Counter
from math import comb, prod
import numpy as np

# Exhaust r=2, k=3, P=4, full affine residue rank, zero packet-residue total.
# An affine change over Z/4 sends three packets to 0,e1,e2: their two
# differences have odd determinant. The fourth packet is then odd in both
# coordinates. Encode (x,y) by x+4*y.
add = np.array([[(a+b) % 4 + 4*((a//4+b//4) % 4) for b in range(16)]
                for a in range(16)])
neg = np.array([(-a) % 4 + 4*((-(a//4)) % 4) for a in range(16)])
mul = np.zeros((4,16), dtype=int)
for j in range(1,4):
    mul[j] = add[mul[j-1], np.arange(16)]

# Any residual multiplicities 0,1,2 are allowed, even at packet values.
E = np.array([t for t in combinations_with_replacement(range(16),6)
              if all(t[i] != t[i+2] for i in range(4))], dtype=np.int16)
n = len(E)
sub = np.zeros((64,n), dtype=np.int16)
for m in range(1,64):
    bit = m & -m
    sub[m] = add[sub[m ^ bit], E[:,bit.bit_length()-1]]

side = (E >> 2) & 1
major = (side.sum(axis=1) > 3).astype(int)  # choose even at ties
ix = np.argsort(side != major[:,None], axis=1, kind="stable")[:,:3]
three = np.take_along_axis(E, ix, axis=1)
assert np.all(((three >> 2) & 1) == major[:,None])
flip_hist = Counter()
minimum = None
maximum = 0

for w in (5,7,13,15):
    packets = [0,1,4,w]
    D = np.zeros((13,16), dtype=np.int64)
    D[0,0] = 1
    packet_total = 0
    for p in packets:
        for _ in range(3):
            D[1:] += D[:-1][:,add[:,neg[p]]]
            packet_total = add[packet_total,p]
    target = add[packet_total,sub[-1]]
    N12 = np.zeros(n, dtype=np.int64)
    Ncomp = np.zeros_like(N12)
    for m in range(64):
        h = m.bit_count()
        N12 += D[12-h,neg[sub[m]]]
        Ncomp += D[6-h,add[target,neg[sub[m]]]]
    assert np.array_equal(N12,Ncomp) and min(N12) > 0

    # Paired packets (0,1),(4,w) lie on the two sides of W=<e1>.
    # a is the dropped endpoint; (u,v) is the retained pair.
    a = np.where(major == 0,4,0)
    u = np.where(major == 0,0,4)
    v = np.where(major == 0,1,w)
    reach = np.zeros(n, dtype=np.uint32)
    least = np.full(n,4)
    for m in range(8):
        s = np.zeros(n,dtype=int)
        for j in range(3):
            s = add[s,three[:,j] if m & (1 << j) else a]
        for z in range(4):
            t = add[s,add[mul[3-z,u],mul[z,v]]]
            reach |= np.left_shift(np.uint32(1),t.astype(np.uint32))
            least = np.where(t == target,np.minimum(least,m.bit_count()),least)
    assert np.all(reach == 65535) and max(least) <= 3
    flip_hist.update(map(int,least))
    i = int(N12.argmin())
    record = (int(N12[i]),w,tuple(map(int,E[i])))
    minimum = record if minimum is None else min(record,minimum)
    maximum = max(maximum,int(N12.max()))

print("r=2,k=3: normalized cases",4*n,"N12 minimum (count,w,extras)",minimum,
      "maximum",maximum,"minimum switches for sigma(S)",dict(sorted(flip_hist.items())))

# A rank-four example engineered to force all three extra switches in this
# construction. Here all extras have last coordinate 2, not merely even.
I = np.eye(4,dtype=int)
O = (0,0,0,0)
packets = [O,tuple(I[0]),O,tuple(I[1]),O,tuple(I[2]),tuple(I[3]),(1,1,1,1)]
extras = [tuple((m >> j) & 1 for j in range(3))+(2,) for m in range(8)]
S = [p for p in packets for _ in range(3)] + extras
cap = Counter(S)
assert len(S) == 32 and sum(c//3 for c in cap.values()) == 8
sigma = np.sum(S,axis=0) % 4
hits = []
reachable = set()
for m in range(8):
    tail = [extras[j] if m & (1<<j) else packets[6] for j in range(3)]
    for z in np.ndindex(4,4,4):
        C = tail + [p for i in range(3)
                    for p in [O]*(3-z[i])+[tuple(I[i])]*z[i]]
        t = tuple(np.sum(C,axis=0) % 4)
        reachable.add(t)
        if t == tuple(sigma):
            hits.append((m,z,Counter(C)))
assert len(reachable) == 256 and len(hits) == 1 and hits[0][0] == 7
m,z,C = hits[0]
assert C <= cap and C.total() == 12 and (cap-C).total() == 20
assert np.all(np.sum(list((cap-C).elements()),axis=0) % 4 == 0)
D = np.zeros((21,4,4,4,4),dtype=np.int64)
D[0,0,0,0,0] = 1
for p in S:
    D[1:] += np.roll(D[:-1],p,axis=(1,2,3,4))
N = int(D[20,0,0,0,0])
assert N == int(D[(12,)+tuple(sigma)])
print("r=4,k=5: sigma",sigma.tolist(),"reachable",len(reachable),
      "extra mask",m,"retained digits",z,
      "profile contribution",prod(comb(c,C[p]) for p,c in cap.items()),
      "unrestricted N20",N)
```
