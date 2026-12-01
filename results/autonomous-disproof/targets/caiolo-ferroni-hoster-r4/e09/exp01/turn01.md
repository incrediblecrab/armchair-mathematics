```python
import itertools, math
from collections import Counter
from fractions import Fraction
import numpy as np

# u itself is a column. Bits 0..7 are spokes, 8..15 rim edges,
# and 16..19 opposite chords. Vertex 8 is the hub.
edges = ([(8,i) for i in range(8)] +
         [(i,(i+1)%8) for i in range(8)] +
         [(i,i+4) for i in range(4)])
N = 1 << len(edges)
ids = np.arange(N, dtype=np.int32)
part = np.arange(9, dtype=np.uint8)[None,:]
for i,j in edges:
    a,b = part[:,i],part[:,j]
    lo,hi = np.minimum(a,b),np.maximum(a,b)
    part = np.concatenate((part,np.where(part == hi[:,None],lo[:,None],part)))
rk = (9 - (part == np.arange(9)).sum(axis=1)).astype(np.int8)
cl = np.zeros(N,dtype=np.int32)
for k,(i,j) in enumerate(edges):
    cl |= (part[:,i] == part[:,j]).astype(np.int32) << k
del part
flats,fi = np.unique(cl,return_inverse=True)
fr = rk[flats]
layers = [np.flatnonzero(rk == j) for j in range(9)]
print("Base flats by rank:", np.bincount(fr).tolist(), flush=True)

# Normalized weights from Propositions 4.6 and 4.7. For rank gap d,
# aw[d] attaches a proper augmented lower flat to an augmented target;
# hw[d] attaches it to the final, nonaugmented target.
def weight(d,m):
    return [(-1)**(d+1+j)*math.comb(m-j,j) for j in range(m//2+1)]
aw = {d:weight(d,d) for d in range(1,10)}
hw = {d:weight(d,d-1) for d in range(1,10)}

def transform(f,sign):
    # All intermediate sums have magnitude <= N * max(abs(input)).
    assert max(abs(int(f.min())),abs(int(f.max()))) * N < 2**63
    for bit in range(20):
        s = 1 << bit
        v = f.reshape(f.shape[0],-1,2*s)
        if sign == 1:
            v[:,:,s:] += v[:,:,:s]
        else:
            v[:,:,s:] -= v[:,:,:s]

# Q(S) is the Boolean Mobius transform, restricted to spanning subsets,
# of the augmented gamma polynomial for the graphic restriction to S.
# Summing Q(S) over rank-j subsets of T counts the augmented polynomials
# of ALL rank-j flats of T, since each S has a unique closure in T.
Q = np.zeros((5,N),dtype=np.int64)
Q[0,0] = 1
for h in range(1,9):
    f = np.zeros((1+h//2,N),dtype=np.int64)
    for j in range(h):
        I = layers[j]
        v = Q[:1+j//2,I]
        w = aw[h-j]
        assert int(np.abs(v).max()) * sum(map(abs,w)) < 2**63
        for k,c in enumerate(w):
            f[k:k+len(v),I] += c*v
    transform(f,1)
    f[:,rk != h] = 0
    transform(f,-1)
    Q[:len(f),layers[h]] = f[:,layers[h]]
del f

# A chain is graph flats followed by inverse-image (vertical) flats.
# C[V] is the continuation after a proper vertical flat over V.
# tail[U] is the continuation after the LAST graph flat, projecting to U.
def add_product(dst,w,v):
    for i,c in enumerate(w):
        for j,y in enumerate(v):
            if c and y:
                assert i+j < 5
                dst[i+j] += c*int(y)
def padded(v):
    return list(v)+[0]*(5-len(v))
C = np.zeros((len(flats),5),dtype=np.int64)
tail = np.zeros_like(C)
for n in range(len(flats)-1,-1,-1):
    U,h = flats[n],int(fr[n])
    vert = padded(hw[8-h]) if h < 8 else [0]*5
    graph = padded(hw[9-h])
    above = ((flats & U) == U)
    for k in range(h+1,8):
        s = C[above & (fr == k)].sum(axis=0).tolist()
        add_product(vert,aw[k-h],s)
        add_product(graph,aw[k+1-h],s)
    if h < 8:
        add_product(graph,aw[1],vert)
    assert max(map(abs,vert+graph))*len(flats) < 2**63
    C[n],tail[n] = vert,graph

W = np.zeros_like(Q)
for h,I in enumerate(layers):
    v,t = Q[:,I],tail[fi[I]].T
    assert 5*int(np.abs(v).max())*int(np.abs(t).max()) < 2**63
    for k in range(1+h//2):
        for j in range(5-k):
            W[j+k,I] += v[k]*t[j]
del Q
assert int(np.abs(W).max())*N < 2**63

types = dict(S=255,R=255<<8,C=15<<16)
polys = {}
for zero,mid,high in itertools.permutations(types):
    # Inclusion-exclusion is already in Q(S). The number eligible on S
    # is A^(h-r0) B^(h-r01) for h=rk(S), U=cl(S).
    i = rk - rk[ids & types[zero]]
    j = rk - rk[ids & (types[zero]|types[mid])]
    key = 9*i+j
    coeff = np.zeros((81,5),dtype=np.int64)
    np.add.at(coeff,key,W.T)
    polys[zero+mid+high] = {divmod(z,9):tuple(map(int,v))
                              for z,v in enumerate(coeff) if np.any(v)}
del W

def value(p,A,B):
    return tuple(sum(v[k]*A**i*B**j for (i,j),v in p.items()) for k in range(5))
def primitive(v):
    while v and not v[-1]:
        v.pop()
    d = math.gcd(*v)
    return [x//d for x in v] if d else []
def variations(s):
    s = [x>0 for x in s if x]
    return sum(a!=b for a,b in zip(s,s[1:]))
def sturm(v):
    a = primitive(list(v))
    b = primitive([i*a[i] for i in range(1,len(a))])
    chain = [a,b]
    while len(b)>1:
        r = a[:]
        while r and len(r)>=len(b):
            d = len(r)-len(b)
            c = r[-1]*(1 if b[-1]>0 else -1)
            r = primitive([x*abs(b[-1])-(c*b[i-d] if i>=d else 0)
                           for i,x in enumerate(r)])
        if not r:
            break
        a,b = b,[-x for x in r]
        chain.append(b)
    return (len(chain[0])-len(chain[-1]),
            variations([s[-1]*(-1)**(len(s)-1) for s in chain]),
            variations([s[0] for s in chain]))

def shift(p):
    z = {}
    for (i,j),v in p.items():
        for l in range(i+1):
            for m in range(j+1):
                c = math.comb(i,l)*math.comb(j,m)*2**(i+j-l-m)
                dst = z.setdefault((l,m),[0]*5)
                for k in range(5):
                    dst[k] += c*v[k]
    return {ij:tuple(v) for ij,v in z.items() if any(v)}

def ev(v,q):
    a,b = q.numerator,q.denominator
    return sum(v[k]*a**k*b**(4-k) for k in range(5))
grid = sorted({-Fraction(m,64)*Fraction(2)**e for e in range(-12,5)
               for m in range(64,129)} | {-Fraction(1,i) for i in range(1,129)})
def separators(vs):
    if min(v[0] for v in vs)<=0 or min(v[4] for v in vs)<=0:
        return None
    neg = [q for q in grid if all(ev(v,q)<0 for v in vs)]
    if not neg:
        return None
    easy = lambda q:(abs(q.numerator)+q.denominator,q.denominator)
    pos = [q for q in grid if neg[0]<q<neg[-1] and all(ev(v,q)>0 for v in vs)]
    if not pos:
        return None
    b = min(pos,key=easy)
    a = min((q for q in neg if q<b),key=easy)
    c = min((q for q in neg if q>b),key=easy)
    return (tuple(map(str,(a,b,c))),
            (min(v[4] for v in vs),min(-ev(v,a) for v in vs),
             min(ev(v,b) for v in vs),min(-ev(v,c) for v in vs),min(v[0] for v in vs)))

allshift = []
for name,p in polys.items():
    counts = Counter()
    failures = []
    for a,b in itertools.product(range(1,13),repeat=2):
        v = value(p,1<<a,1<<b)
        result = sturm(v)
        counts[result] += 1
        if result[1]-result[2] != result[0]:
            failures.append((a,b,v,result))
    z = list(shift(p).values())
    allshift.extend(z)
    i,j = max(k[0] for k in p),max(k[1] for k in p)
    print(name, "A=B=2:",value(p,2,2), "Sturm:",dict(counts),
          "deficits:",failures[:2], "corner:",(i,j),p.get((i,j)),
          "shifted count:",len(z),"certificate:",separators(z),flush=True)
print("Joint shifted certificate:",len(allshift),separators(allshift))
```
