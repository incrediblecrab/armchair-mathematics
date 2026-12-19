```python
from collections import Counter
from fractions import Fraction
from math import gcd
from time import monotonic
import numpy as np

# Rebuild the cyclic columns and all eight maximal rows for Sp6(2).
# Coordinates come in three hyperbolic pairs (x_i,y_i).
start = monotonic()
N = 1451520
V = range(64)
E = [1 << i for i in range(6)]
I = bytes(V)
def pair(a,b):
    swap = ((a & 21) << 1) | ((a & 42) >> 1)
    return (swap & b).bit_count() & 1
def quad(a):
    return ((a & (a >> 1)) & 21).bit_count() & 1
def linear(cols):
    p = [0]
    for v in cols:
        p += [w ^ v for w in p]
    return bytes(p)
def encode(p):
    return sum(p[e] << (6*j) for j,e in enumerate(E))
def decode(k):
    return linear([(int(k) >> (6*j)) & 63 for j in range(6)])
def multiply(a,b):
    return b.translate(a + bytes(range(64,256)))
def powers(a):
    pw = [I]
    v = a
    while v != I:
        pw.append(v)
        v = multiply(a,v)
    return pw

# List every ordered symplectic basis; no random class sampling.
form = np.array([[pair(a,b) for b in V] for a in V],dtype=np.uint8)
A = np.empty((1,0),dtype=np.uint8)
for i,e in enumerate(E):
    target = np.array([pair(f,e) for f in E[:i]],dtype=np.uint8)
    chunks = []
    for v in range(1,64):
        rows = A[np.all(form[A,v] == target,axis=1)]
        chunks.append(np.column_stack((rows,np.full(len(rows),v,dtype=np.uint8))))
    A = np.concatenate(chunks)
assert len(A)==N
keys = np.sort(sum(A[:,j].astype(np.uint64) << (6*j) for j in range(6)))
assert np.all(keys[1:]>keys[:-1])
del A,chunks,rows

gens = [bytes(w ^ (v if pair(v,w) else 0) for w in V) for v in E+[5,20]]
orbit = [1]
visited = {1}
for w in orbit:
    for s in gens:
        if s[w] not in visited:
            visited.add(s[w])
            orbit.append(s[w])
assert len(orbit)==63   # conjugation thus gives every symplectic transvection

# Conjugation by each generator is linear in the 36 entries of a matrix.
tabs = []
for s in gens:
    tabs.append(np.array([[sum((s[v] if s[e] & f else 0) << (6*i)
                               for i,e in enumerate(E)) for v in V] for f in E],
                         dtype=np.uint64))

rc = np.full(N,-1,dtype=np.int16)
cols = []
for j in range(N):
    if rc[j]>=0:
        continue
    g = decode(keys[j])
    pw = powers(g)
    k = len(pw)
    prim = [encode(t) for i,t in enumerate(pw) if gcd(i,k)==1]
    inds = np.searchsorted(keys,np.array(prim,dtype=np.uint64))
    assert np.all(rc[inds]==-1)
    label = len(cols)
    rc[inds] = label
    count = len(inds)
    while len(inds):
        w = keys[inds]
        digits = [(w >> (6*i)) & 63 for i in range(6)]
        front = []
        for tab in tabs:
            z = tab[0,digits[0]].copy()
            for i in range(1,6):
                z ^= tab[i,digits[i]]
            ix = np.searchsorted(keys,z)
            assert np.array_equal(keys[ix],z)
            ix = ix[rc[ix]<0]
            rc[ix] = label
            front.append(ix)
        inds = np.concatenate(front)
        count += len(inds)
    norm,r = divmod(N*len(prim),count)
    assert not r and norm%k==0
    cols.append((k,g,len(prim),norm,label,count))

cols.sort(key=lambda c:(c[0],c[4]))
relab = {c[4]:i for i,c in enumerate(cols)}
x = []
for i,(k,g,phi,norm,label,count) in enumerate(cols):
    counts = Counter(relab[int(rc[t])] for t in np.searchsorted(
        keys,np.array([encode(t) for t in powers(g)],dtype=np.uint64)))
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
print("Sp6(2):",len(x),"cyclic columns; exact weights verified.",flush=True)

def orbit_of(seed,act):
    todo,seen = [seed],{seed}
    for v in todo:
        for s in gens:
            w = act(s,v)
            if w not in seen:
                todo.append(w)
                seen.add(w)
    return todo
def subset(s,v):
    return tuple(sorted(s[i] for i in v))
def space(basis):
    return tuple(sorted(set(linear(basis))-{0}))

# The G2(2) subgroup fixes the split Cayley hexagon. In split Zorn
# octonions, v=(u,w) lifts to the square-zero matrix (a,u;w,a),
# a=u.w. Two distinct points lie on a hexagon line iff the lifts multiply to 0.
def halves(v):
    return tuple(sum(((v>>(2*j+h))&1)<<j for j in range(3)) for h in (0,1))
def dot(u,v):
    return (u&v).bit_count()&1
def cross(u,v):
    return sum(((((u>>((j+1)%3))&(v>>((j+2)%3))) ^
                 ((v>>((j+1)%3))&(u>>((j+2)%3))))&1)<<j for j in range(3))
def zero_product(v,t):
    u,w = halves(v)
    y,z = halves(t)
    a,b = dot(u,w),dot(y,z)
    return ((a*b)==dot(u,z)==dot(w,y)
            and (a*y ^ b*u ^ cross(w,z))==0
            and (b*w ^ a*z ^ cross(u,y))==0)
hexagon = tuple(sorted({tuple(sorted((v,t,v^t))) for v in range(1,64)
                        for t in range(1,v) if zero_product(v,t)}))
assert len(hexagon)==63
def line_system(s,L):
    return tuple(sorted(subset(s,v) for v in L))

# F8-structure: multiply the x-coordinates by alpha, with alpha^3=alpha+1,
# and the y-coordinates by the transpose matrix in the dual basis.
def expand(u,v):
    return sum(((u>>i)&1)<<(2*i) | ((v>>i)&1)<<(2*i+1) for i in range(3))
mcols = [2,4,3]
tcols = [sum(((c>>j)&1)<<i for i,c in enumerate(mcols)) for j in range(3)]
scalar = bytes(expand(linear(mcols)[u],linear(tcols)[w]) for u,w in map(halves,V))
field = tuple(sorted(powers(scalar)[1:]))
assert len(field)==6
def field_action(s,F):
    si = bytes(s.index(i) for i in V)
    return tuple(sorted(multiply(s,multiply(f,si)) for f in F))

tests = [
    ("O6-",tuple(i for i in V if quad(i)==pair(i,3)),subset,28),
    ("O6+",tuple(i for i in V if not quad(i)),subset,36),
    ("vector",space([1]),subset,63),
    ("G2(2)",hexagon,line_system,120),
    ("Lagrangian",space([1,4,16]),subset,135),
    ("isotropic plane",space([1,4]),subset,315),
    ("nondegenerate plane",space([1,2]),subset,336),
    ("SL2(8):3",field,field_action,960),
]
results = []
for name,seed,act,index in tests:
    orbit = orbit_of(seed,act)
    assert len(orbit)==index,(name,len(orbit))
    row = [sum(act(g,v)==v for v in orbit) for _,g,_,_,_,_ in cols]
    assert row[0]==index and sum(m*w for m,w in zip(row,x))==N
    omitted = [(i,cols[i][0],w) for i,(m,w) in enumerate(zip(row,x)) if not m]
    D = sum(w for _,_,w in omitted)
    results.append((Fraction(D,N),name,index,D))
    print(name,"index",index,"D",D,"delta",Fraction(D,N),
          "89|G|-325D",89*N-325*D,flush=True)
    if 325*D<89*N:
        print("HIT: stabilizer of seed",seed,"omitted (column,order,count)",omitted,flush=True)
print("Sp6(2) minimum:",min(results),"seconds",round(monotonic()-start,1))
```
