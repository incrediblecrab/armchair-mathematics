```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
import numpy as np

# Rebuild the cyclic columns and the maximal rows of Sp4(4).
# Field elements use two bits with alpha^2 = alpha+1. A vector packs
# (x0,y0,x1,y1) into a byte, and a matrix packs its columns into 32 bits.
N = 979200
def mul(a,b):
    v = 0
    while b:
        if b&1: v ^= a
        b >>= 1
        a <<= 1
        if a&4: a ^= 7
    return v

F = np.array([[mul(a,b) for b in range(4)] for a in range(4)],dtype=np.uint8)
V = np.arange(256,dtype=np.uint8)
E = np.array([1,4,16,64],dtype=np.uint8)
coord = np.array([(V >> (2*i)) & 3 for i in range(4)])
scale = np.array([np.bitwise_xor.reduce([F[a,coord[i]] << (2*i) for i in range(4)],axis=0)
                  for a in range(4)],dtype=np.uint8)
B = np.bitwise_xor.reduce([F[coord[i,:,None],coord[i^1,None,:]] for i in range(4)],axis=0)
def linear(cols):
    return np.bitwise_xor.reduce([scale[coord[i],c] for i,c in enumerate(cols)],axis=0)
def encode(g):
    return sum(int(g[e]) << (8*j) for j,e in enumerate(E))
def decode(key):
    return linear([(int(key) >> (8*j))&255 for j in range(4)])

# Choose a hyperbolic pair, then a hyperbolic pair in its complement.
keys = np.empty(N,dtype=np.uint32)
pos = 0
for a in range(1,256):
    bs = np.flatnonzero(B[a]==1)
    bs0,cs = np.where((B[a]==0)&(B[bs]==0)&(V!=0))
    bs1,ds = np.where((B[a]==0)&(B[bs[bs0]]==0)&(B[cs]==1))
    u = bs0[bs1]
    chunk = np.uint32(a) | (bs[u].astype(np.uint32)<<8) | (cs[bs1].astype(np.uint32)<<16) | (ds.astype(np.uint32)<<24)
    assert len(chunk)==3840
    keys[pos:pos+len(chunk)] = chunk
    pos += len(chunk)
assert pos==N
keys.sort()
assert np.all(keys[1:]>keys[:-1])

gens = [V ^ scale[B[v],v] for v in [*E,*scale[2,E],17]]
vg = [1]
seen = {1}
for a in vg:
    for g in gens:
        b = int(g[a])
        if b not in seen:
            seen.add(b)
            vg.append(b)
assert len(vg)==255  # all transvections are thus conjugate into our subgroup

tabs = []
for s in gens:
    assert np.array_equal(s[s],V)
    tab = np.zeros((4,256),dtype=np.uint32)
    for j in range(4):
        for i in range(4):
            coef = coord[j,s[E[i]]]
            tab[j] |= scale[coef,s].astype(np.uint32) << (8*i)
    tabs.append(tab)

def powers(g):
    pw,v = [V],g
    while not np.array_equal(v,V):
        pw.append(v)
        v = g[v]
    return pw

rc = np.full(N,-1,dtype=np.int16)
cols = []
for j in range(N):
    if rc[j]>=0: continue
    g = decode(keys[j])
    pw = powers(g)
    k = len(pw)
    prim = [encode(t) for i,t in enumerate(pw) if gcd(i,k)==1]
    inds = np.searchsorted(keys,np.array(prim,dtype=np.uint32))
    label = len(cols)
    assert np.all(rc[inds]<0)
    rc[inds] = label
    count = len(inds)
    while len(inds):
        w = keys[inds]
        ds = [(w>>(8*i))&255 for i in range(4)]
        front = []
        for tab in tabs:
            z = tab[0,ds[0]]^tab[1,ds[1]]^tab[2,ds[2]]^tab[3,ds[3]]
            ix = np.searchsorted(keys,z)
            assert np.array_equal(keys[ix],z)
            ix = ix[rc[ix]<0]
            rc[ix] = label
            front.append(ix)
        inds = np.concatenate(front)
        count += len(inds)
    norm,r = divmod(N*len(prim),count)
    assert not r and N%norm==0 and norm%k==0
    cols.append((k,g,len(prim),norm,label,count))

cols.sort(key=lambda c:(c[0],c[4]))
relab = {c[4]:i for i,c in enumerate(cols)}
x = []
for i,(k,g,phi,norm,label,count) in enumerate(cols):
    ix = np.searchsorted(keys,np.array([encode(t) for t in powers(g)],dtype=np.uint32))
    counts = Counter(relab[int(rc[t])] for t in ix)
    row = []
    for j,(_,_,ph,nj,_,_) in enumerate(cols):
        m,r = divmod(counts[j]*nj,k*ph)
        assert not r
        row.append(m)
    assert not any(row[i+1:])
    w,r = divmod(N-sum(m*z for m,z in zip(row,x)),row[i])
    assert not r and w==count
    x.append(w)
assert sum(x)==N

point = scale[1:].min(axis=0)
points = sorted(set(point[1:].tolist()))
assert len(points)==85
def plane(a,b):
    return tuple(sorted({int(point[scale[s,a]^scale[t,b]]) for s in range(4)
                         for t in range(4) if s or t}))
planes = {plane(a,b) for a,b in combinations(points,2)}
lag = sorted(L for L in planes if not B[L[0],L[1]])
nondeg = sorted(set(planes)-set(lag))
def perp(L):
    return tuple(v for v in points if not B[L[0],v] and not B[L[1],v])
decomps = sorted({tuple(sorted((L,perp(L)))) for L in nondeg})
Q0 = F[coord[0],coord[1]]^F[coord[2],coord[3]]
quadrics = [tuple(v for v in points if Q0[v]==F[B[a,v],B[a,v]]) for a in range(256)]
assert len(set(quadrics))==256
def sub(g,L): return tuple(sorted(int(point[g[v]]) for v in L))
def family(g,S): return tuple(sorted(sub(g,L) for L in S))
def orbit(seed,act):
    S = [seed]
    seen = {seed}
    for v in S:
        for g in gens:
            w = act(g,v)
            if w not in seen:
                S.append(w)
                seen.add(w)
    return S

# beta^2+beta+alpha=0 defines F16 over F4. On x-coordinates use its
# multiplication matrix and on y-coordinates the transpose matrix.
T = linear([16,128,18,68])
assert np.array_equal(T[T]^T,scale[2])
spread = tuple(sorted({plane(v,int(T[v])) for v in points}))
assert len(spread)==17 and set(spread)<=set(lag)
subfield = tuple(v for v in points if all(coord[i,v]<=1 for i in range(4)))
assert len(subfield)==15
tests = [
    ("point",[(v,) for v in points],sub,85),
    ("Lagrangian",lag,sub,85),
    ("minus quadric",[L for L in quadrics if len(L)==17],sub,120),
    ("extension-field spread",orbit(spread,family),family,120),
    ("plus quadric",[L for L in quadrics if len(L)==25],sub,136),
    ("orthogonal decomposition",decomps,family,136),
    ("Sp4(2) subgeometry",orbit(subfield,sub),sub,1360),
]
print("Sp4(4) order",N,"complete cyclic columns",len(x),flush=True)
results = []
for name,O,act,index in tests:
    assert len(O)==index and set(orbit(O[0],act))==set(O)
    row = [sum(act(g,v)==v for v in O) for _,g,_,_,_,_ in cols]
    assert row[0]==index and sum(m*w for m,w in zip(row,x))==N
    omitted = [(i,cols[i][0],w) for i,(m,w) in enumerate(zip(row,x)) if m==0]
    D = sum(t[2] for t in omitted)
    results.append((Fraction(D,N),name,index,D))
    print(name,"index",index,"D",D,"delta",Fraction(D,N),"margin",89*N-325*D,flush=True)
    if 325*D<89*N:
        print("HIT: stabilizer of",O[0],"omitted (column,order,count)",omitted,flush=True)
print("Sp4(4) minimum:",min(results))
```
