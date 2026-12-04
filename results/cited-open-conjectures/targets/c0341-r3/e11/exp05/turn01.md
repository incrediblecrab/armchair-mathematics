```python
import itertools as it
import numpy as np
from collections import Counter

R = (4, 3, 4, 4, 3)
phases = sorted({R[i:] + R[:i] for i in range(5)})
rim = [(j, (j+1)%5) for j in range(5)]
spokes = [(j, 5) for j in range(5)]
cross = [(j, 5+(j+t)%5) for j in range(5) for t in (0, 1)]
P = range(1, 5)

# A triangle forbids exactly a violated triangle inequality or a sum above 9.
def triangle(a, b, c):
    return 2*max(a,b,c) <= a+b+c <= 9

def necklaces(bounds):
    # bounds[i] is the rim label in the triangle joining x[i] to x[i+1].
    def visit(x):
        if len(x) == len(bounds):
            if triangle(x[-1], x[0], bounds[-1]):
                yield tuple(x)
            return
        for p in P:
            if not x or triangle(x[-1], p, bounds[len(x)-1]):
                yield from visit(x+[p])
    yield from visit([])

def distances(n, edges, labels):
    # Parity lift of the paired paths, suppressing their private interiors.
    z = np.asarray(labels, dtype=np.int16)
    d = np.full((len(z), 2*n, 2*n), 200, dtype=np.int16)
    idx = np.arange(2*n)
    d[:, idx, idx] = 0
    for i, (u,v) in enumerate(edges):
        for t in (0,1):
            a = u+t*n
            for b, w in ((v+t*n, 2*z[:,i]), (v+(1-t)*n, 9-2*z[:,i])):
                d[:,a,b] = d[:,b,a] = w
    for k in range(2*n):
        np.minimum(d, d[:,:,k,None] + d[:,None,k,:], out=d)
    return d

def enumerate_piece(B=None):
    cap = B is None
    n = 6 if cap else 10
    fixed = R if cap else R+B
    edges = rim+spokes if cap else rim+[(u+5,v+5) for u,v in rim]+cross
    bounds = R if cap else tuple(v for j in range(5) for v in (B[j],R[j]))
    raw = list(necklaces(bounds))
    good = []
    terminals = np.arange(n)
    rings = [(0,R)] if cap else [(0,R),(5,B)]
    refs = {r: distances(5,rim,[r])[0,:5,:] for _,r in rings}
    for lo in range(0,len(raw),128):
        chunk = raw[lo:lo+128]
        d = distances(n,edges,[fixed+x for x in chunk])
        ok = (d[:,terminals,terminals+n].min(axis=1) >= 9)
        for start,r in rings:
            ix = np.arange(start,start+5)
            proj = d[ok][:,ix,:][:,:,np.r_[ix,ix+n]]
            assert np.all(proj == refs[r])
        good.extend(x for x,flag in zip(chunk,ok) if flag)
    return len(raw), good

def reflect_cap(x):
    return tuple(x[(1-j)%5] for j in range(5))

def reflect_band(B,x):
    # Reflection preserving the distinguished first ring sends
    # A_j to A_(1-j) and B_j to B_(2-j).
    return (tuple(B[(1-j)%5] for j in range(5)),
            tuple(x[2*((1-j)%5)+1-t] for j in range(5) for t in (0,1)))

nc,caps = enumerate_piece()
capset = set(caps)
assert all(reflect_cap(x) in capset for x in caps)
print("caps: triangle passes, eligible labeled, distinguished-ring orbits:",
      nc,len(caps),sum(x<=reflect_cap(x) for x in caps))

bands = set()
for B in phases:
    nb,xs = enumerate_piece(B)
    print("band outer rim",B,"triangle passes",nb,"eligible labeled",len(xs))
    bands.update((B,x) for x in xs)
assert all(reflect_band(B,x) in bands for B,x in bands)
borb = sorted((B,x) for B,x in bands if (B,x)<=reflect_band(B,x))
print("bands: eligible labeled, distinguished-ring orbits:",len(bands),len(borb))
print("all eligible pieces preserve both parity distances on every boundary ring")

triples = [v for v in range(128) if v.bit_count()==3]
def accepts(u,v,p):
    return 3-p <= (u&v).bit_count() <= 4-p
def law(vs):
    return tuple(sorted(sum(((v>>c)&1)<<i for i,v in enumerate(vs)) for c in range(7)))

# R[0]=4 forces disjoint first two triples; fix these by a color permutation.
laws = {}
def color(vs):
    if len(vs)==5:
        if accepts(vs[-1],vs[0],R[-1]):
            laws.setdefault(law(vs),tuple(vs))
        return
    for u in triples:
        if accepts(vs[-1],u,R[len(vs)-1]):
            color(vs+[u])
color([7,56])
keys = sorted(laws)
rep = np.array([laws[z] for z in keys],dtype=np.uint8)
pop = np.array([i.bit_count() for i in range(128)],dtype=np.int8)
ov = pop[rep[:,None,:] & np.array(triples,dtype=np.uint8)[None,:,None]]
capOK = []
for x in caps:
    s = np.array(x,dtype=np.int8)
    capOK.append(((ov>=3-s)&(ov<=4-s)).all(axis=2).any(axis=1))
capOK = np.array(capOK)
common = np.flatnonzero(capOK.all(axis=0))
print("integer seven-color trace laws:",len(keys))
print("number of extendible laws per eligible labeled cap:",
      sorted(Counter(map(int,capOK.sum(axis=1))).items()))
print("common to every cap:",len(common),"; first common laws:",
      [keys[i] for i in common[:8]])
np.savez_compressed("pentacylinder_k3_pieces_v1.npz",
    caps=np.array(caps,dtype=np.int8), capOK=capOK, laws=np.array(keys,dtype=np.uint8),
    reps=rep, bands=np.array([b+x for b,x in sorted(bands)],dtype=np.int8),
    orbits=np.array([b+x for b,x in borb],dtype=np.int8))
```
