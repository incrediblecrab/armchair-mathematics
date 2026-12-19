```python
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from pathlib import Path
import numpy as np

for pattern in ("**/[Tt][Oo][Mm][Ll][Ii][Bb]*/PackageInfo.g",
                "**/gap-tomlib*.deb", "**/tomlib*.tar.*"):
    for path in Path(".").glob(pattern):
        print("Offline TomLib source:", path, flush=True)

# Sp4(4): cyclic columns from all symplectic bases, and the seven
# maximal rows from the even-characteristic Sp4 subgroup classification.
q, N = 4, 979200
bound = Fraction(89, 325)
E = [1, 4, 16, 64]
V = np.arange(256, dtype=np.uint8)
F = np.arange(4, dtype=np.uint8)

def m4(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a = (a << 1) ^ (7 if a & 2 else 0)
        b >>= 1
    return r

M = np.array([[m4(a,b) for b in range(4)] for a in range(4)], dtype=np.uint8)
scale = np.array([[sum(m4(a, (v >> (2*i)) & 3) << (2*i) for i in range(4))
                   for v in range(256)] for a in range(4)], dtype=np.uint8)
coord = np.array([(V >> (2*i)) & 3 for i in range(4)])
pair = np.bitwise_xor.reduce([M[coord[i,:,None], coord[i^1,None,:]] for i in range(4)])
Q0 = M[coord[0],coord[1]] ^ M[coord[2],coord[3]]

A = np.empty((N, 4), dtype=np.uint8)
at = 0
for x in range(1, 256):
    ys = V[pair[x] == 1]
    perp = V[(pair[x] == 0) & (V != 0)]
    i,j = np.nonzero(pair[ys[:,None],perp] == 0)
    Z = perp[j].reshape(len(ys), 15)
    i,j,k = np.nonzero(pair[Z[:,:,None], Z[:,None,:]] == 1)
    end = at + len(i)
    A[at:end] = np.column_stack((np.full(len(i),x), ys[i], Z[i,j], Z[i,k]))
    at = end
assert at == N

def keys(B):
    return np.ascontiguousarray(B, dtype=np.uint8).reshape(-1,4).view("<u4").ravel()

sort = np.argsort(keys(A))
sk = keys(A)[sort]
assert np.all(sk[1:] > sk[:-1])

def lookup(B):
    k = keys(B)
    i = np.searchsorted(sk,k)
    assert np.array_equal(sk[i],k)
    return sort[i]

def act(B, Y):
    return np.bitwise_xor.reduce([scale[(Y >> (2*i)) & 3, B[:,i,None]] for i in range(4)])

# For this alternating form B^{-1} = J B^T J.
Ai = np.empty_like(A)
for j in range(4):
    Ai[:,j] = np.bitwise_or.reduce([((A[:,i^1] >> (2*(j^1))) & 3) << (2*i)
                                    for i in range(4)])
for b in range(0,N,32768):
    assert np.all(act(A[b:b+32768],Ai[b:b+32768]) == E)

def eltmap(B):
    return act(B.reshape(1,4), V.reshape(1,256))[0]

def orbit(g):
    k = np.empty(N, dtype=np.uint32)
    for b in range(0,N,32768):
        end = min(N,b+32768)
        k[b:end] = keys(act(A[b:end],g[Ai[b:end]]))
    unique = np.unique(k)
    j = np.searchsorted(sk,unique)
    assert np.array_equal(sk[j],unique)
    return sort[j]

labels = np.full(N,-1,dtype=np.int16)
cols = []
while np.any(labels < 0):
    a = int(np.flatnonzero(labels < 0)[0])
    c, g = len(cols), eltmap(A[a])
    powers, z = [V], g
    while not np.array_equal(z,V):
        powers.append(z)
        z = g[z]
    d = len(powers)
    generators = lookup(np.stack([v[E] for k,v in enumerate(powers) if gcd(k,d)==1]))
    conjugates = orbit(g)
    central, rem = divmod(N,len(conjugates))
    assert not rem
    normal = central * int(np.isin(generators,conjugates).sum())
    diag, rem = divmod(normal,d)
    assert not rem and N % normal == 0
    mass, rem = divmod(N*len(generators), d*diag)
    assert not rem and np.all(labels[conjugates] < 0)
    labels[conjugates] = c
    for b in generators:
        if labels[b] != c:
            conjugates = orbit(eltmap(A[b]))
            assert np.all(labels[conjugates] < 0)
            labels[conjugates] = c
    assert np.count_nonzero(labels == c) == mass
    cols.append((g,d,diag,mass))
assert sum(t[3] for t in cols) == N
print("Sp4(4):",len(cols),"cyclic classes, unrestricted mass",sum(t[3] for t in cols),
      flush=True)

points = {tuple(sorted(map(int,scale[1:,v]))) for v in range(1,256)}
planes = {}
for U,W in combinations(points,2):
    u,w = U[0],W[0]
    L = tuple(sorted(map(int,(scale[:,u,None] ^ scale[:,w]).ravel())))
    planes[L] = (u,w)
iso = {L for L,(u,w) in planes.items() if not pair[u,w]}
nd = planes.keys() - iso
decomps = set()
for L in nd:
    u,w = planes[L]
    K = tuple(map(int,V[(pair[u]==0) & (pair[w]==0)]))
    assert K in nd and K != L
    decomps.add(tuple(sorted((L,K))))
assert (len(points),len(iso),len(nd),len(decomps)) == (85,85,272,136)

def image(g,L):
    return tuple(sorted(int(g[x]) for x in L))

rows = []
for H,S in [("point parabolic",points),("Lagrangian parabolic",iso)]:
    rows.append((H,len(S),[sum(image(g,L)==L for L in S) for g,_,_,_ in cols]))
rows.append(("Sp2(4) wr S2",len(decomps),
             [sum(tuple(sorted((image(g,L),image(g,K)))) == (L,K) for L,K in decomps)
              for g,_,_,_ in cols]))

# Compatible quadratic forms are Q0 plus squared linear functionals.
sq = M[F,F]
quads = np.stack([Q0 ^ np.bitwise_xor.reduce([M[a[i],sq[coord[i]]] for i in range(4)])
                  for a in product(range(4),repeat=4)])
zero_counts = np.sum(quads==0,axis=1)
assert set(zero_counts) == {52,76}
for H,nz,expected in [("O4-(4)",52,120),("O4+(4)",76,136)]:
    Q = quads[zero_counts==nz]
    assert len(Q)==expected
    rows.append((H,len(Q),[int(np.all(Q[:,g[E]] == Q[:,E],axis=1).sum())
                            for g,_,_,_ in cols]))

def local(H,indices,size):
    assert len(indices) == len(np.unique(indices)) == size and N % size == 0
    hist = np.bincount(labels[indices],minlength=len(cols))
    index = N//size
    m = []
    for h,(_,_,_,mass) in zip(hist,cols):
        fix,rem = divmod(index*int(h),mass)
        assert not rem
        m.append(fix)
    rows.append((H,index,m))

local("Sp4(2) subfield",np.flatnonzero(np.all((A & 170)==0,axis=1)),720)

# F16 = F4[t]/(t^2+t+omega). In F16^2 use the basis and trace-dual
# basis of F16/F4 so that Tr(det) becomes our original symplectic form.
def m16(x,y):
    a,b,c,d = x&3,x>>2,y&3,y>>2
    bd = m4(b,d)
    return (m4(a,c)^m4(2,bd)) | ((m4(a,d)^m4(b,c)^bd)<<2)

fr = [m16(m16(x,x),m16(x,x)) for x in range(16)]
tr = [x^fr[x] for x in range(16)]
assert set(tr) == set(range(4))
def enc(u,v):
    return (u&3) | (tr[v]<<2) | ((u>>2)<<4) | (tr[m16(4,v)]<<6)

uv = {enc(u,v):(u,v) for u,v in product(range(16),repeat=2)}
assert len(uv) == 256
base = [uv[e] for e in E]
field = []
for a,b,c,d in product(range(16),repeat=4):
    if m16(a,d)^m16(b,c) != 1:
        continue
    for inputs in [base,[(fr[u],fr[v]) for u,v in base]]:
        field.append([enc(m16(a,u)^m16(b,v),m16(c,u)^m16(d,v)) for u,v in inputs])
local("Sp2(16):2 extension field",lookup(field),8160)

assert len(rows) == 7
res = []
for H,index,m in rows:
    assert next(f for f,t in zip(m,cols) if t[1]==1) == index
    assert sum(f*t[3] for f,t in zip(m,cols)) == N
    omitted = tuple((c,d,diag,w) for c,((_,d,diag,w),f) in enumerate(zip(cols,m)) if not f)
    D = sum(t[-1] for t in omitted)
    res.append((Fraction(D,N),index,H,D,omitted))
for delta,index,H,D,omitted in sorted(res):
    print(H,"index",index,"D",D,"delta",delta,"signed margin",325*D-89*N)
    if delta == min(r[0] for r in res) or delta <= bound:
        print(" omitted (column,order,diagonal mark,mass)",omitted)
print("ties",sum(r[0]==bound for r in res),"violations",sum(r[0]<bound for r in res),
      "smallest positive gap",min(r[0]-bound for r in res if r[0]>bound))
```
