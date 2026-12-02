```python
from itertools import combinations
from collections import Counter
import numpy as np
import sympy as sp

# Co1 on coordinate frames: compute directly in the 24-dimensional
# binary module L/2L, without storing a permutation matrix on frames.
N = 1 << 24
I = np.arange(24)
units = np.left_shift(np.uint32(1), I.astype(np.uint32))
P = sum(1 << j for j in (0,1,5,6,7,9,11))
C = [0]
for j in range(12):
    C += [w ^ (P << j) for w in C]
C = [w | ((w.bit_count() & 1) << 23) for w in C]
O = sorted(w for w in C if w.bit_count() == 8)
assert len(O) == 759
ech = {}
for w in C:
    while w:
        j = (w & -w).bit_length()-1
        if j not in ech:
            ech[j] = w
            break
        w ^= ech[j]
assert len(ech) == 12 and 0 in ech and 23 not in ech

# Upper triangular Z-basis of the Leech lattice in integer coordinates
# (minimal squared norm 32).  Its determinant is 2^36.
B = np.zeros((24,24), dtype=np.int64)
B[0] = 1
B[0,23] = -3
for j in range(1,23):
    if j in ech:
        B[j] = 2*((ech[j] >> I) & 1)
    else:
        B[j,[j,23]] = 4
B[23,23] = 8
assert np.all(B == np.triu(B)) and sum(int(v).bit_length()-1 for v in B.diagonal()) == 36

def encode(v):
    v = v.copy()
    code = np.zeros(len(v),np.uint32)
    for j in range(24):
        assert np.all(v[:,j] % B[j,j] == 0)
        q = v[:,j] // B[j,j]
        code |= (q.astype(np.uint32)&1) << np.uint32(j)
        v -= q[:,None]*B[j]
    assert not v.any()
    return code

def lut(m):
    t = np.zeros((3,256),np.uint32)
    for i in range(1,256):
        lb = i & -i
        t[:,i] = t[:,i-lb] ^ m[lb.bit_length()-1::8]
    return t

def act(t,v):
    return t[0,v&255] ^ t[1,(v>>8)&255] ^ t[2,v>>16]

def inverse(m):
    rows = [int(x) | (1 << (24+j)) for j,x in enumerate(m)]
    for j in range(24):
        k = next(k for k in range(j,24) if rows[k]>>j&1)
        rows[j],rows[k] = rows[k],rows[j]
        for k in range(24):
            if k != j and rows[k]>>j&1:
                rows[k] ^= rows[j]
    assert [z & (N-1) for z in rows] == list(map(int,units))
    return np.array([z>>24 for z in rows],np.uint32)

mg = [np.array(list(bytes.fromhex(t))) for t in (
    '0102030405060708090a0b0c0d0e0f101112131415160017',
    '17160b0f1109130d14051002150712030a040e06080c0100',
    '0010030802130d0e0904050a010c1115060f12140b071617')]
K = [encode(B[:,np.argsort(g)]) for g in mg]
# -I acts trivially modulo 2L. Omit the echelon vector at pivot 0:
# the remaining eleven codewords are independent modulo the all-one word.
K += [encode(B*(1-2*((w >> I)&1))) for j,w in sorted(ech.items()) if j != 0]
root = int(encode(B[23:24])[0])
T0 = (3 << 22) | 3
sext = [T0]+[T0^w for w in O if (T0&w)==T0]
J = np.array([[j for j in I if t>>int(j)&1] for t in sext])
assert J.shape==(6,4) and len(set(J.ravel()))==24
v = B[:,J]
ss = v.sum(axis=2)
assert (ss%2==0).all()
w = ss[:,:,None]//2-v
w[:,0,:] *= -1
v = np.empty_like(B)
v[:,J] = w
had = encode(v)
mats = K+[had]
fg = [lut(m) for m in mats]
ig = [lut(inverse(m)) for m in mats]
assert all(np.array_equal(act(ti,act(t,units)),units) for ti,t in zip(ig,fg))
assert all(act(t,np.uint32(root))==root for t in fg[:-1])
assert np.array_equal(act(fg[-1],had),units)

# Partition all binary vectors into full monomial-stabilizer orbits.
# The predecessor generator reconstructs a transporter to any point.
lab = np.full(N,255,np.uint8)
by = np.full(N,255,np.uint8)
roots = []
sizes = []
for start in range(0,N,1<<18):
    un = np.flatnonzero(lab[start:start+(1<<18)]==255)+start
    for pos0 in un:
        if lab[pos0]!=255:
            continue
        pos = int(pos0)
        i = len(roots)
        assert i<255
        roots.append(pos)
        lab[pos] = i
        front = np.array([pos],np.uint32)
        total = 0
        while len(front):
            total += len(front)
            new = []
            for j,t in enumerate(fg[:-1]):
                z = act(t,front)
                z = z[lab[z]==255]
                lab[z] = i
                by[z] = j
                new.append(z)
            front = np.concatenate(new)
        sizes.append(total)
assert sum(sizes)==N and 255 not in lab
print("Monomial stabilizer on L/2L: orbit count",len(roots),flush=True)

def kpath(z):
    z = np.uint32(z)
    word = []
    while by[z]!=255:
        j = int(by[z])
        word.append(j+1)
        z = act(ig[j],z)
    return word[::-1]
def rev(word):
    return [-g for g in reversed(word)]
def product(word):
    m = units.copy()
    for g in word:
        m = act(fg[g-1] if g>0 else ig[-g-1],m)
    return lut(m)

# For each transition between K-orbits retain an actual witness for had.
rall = len(roots)
edge = {}
for start in range(0,N,1<<18):
    v = np.arange(start,start+(1<<18),dtype=np.uint32)
    h = act(fg[-1],v)
    key = lab[v].astype(np.uint32)*rall+lab[h]
    val,loc = np.unique(key,return_index=True)
    for k,j in zip(val,loc):
        edge.setdefault(divmod(int(k),rall),int(v[j]))
r0 = int(lab[root])
assert roots[r0]==root and sizes[r0]==1
orb = [r0]
words = {r0:[]}
for i in orb:
    for (a,b),z in edge.items():
        if a!=i or b in words:
            continue
        h = act(fg[-1],np.uint32(z))
        words[b] = words[a]+kpath(z)+[len(fg)]+rev(kpath(h))
        assert act(product(words[b]),np.uint32(root))==roots[b]
        orb.append(b)
degree = sum(sizes[i] for i in orb)
assert degree==8292375
assert degree*(1<<11)*244823040 == 4157776806543360000
r = len(orb)
print("Co1/(2^11:M24) frames, degree",degree,"rank",r,
      "subdegrees",[sizes[i] for i in orb],flush=True)

rel = np.full(rall,-1,np.int16)
rel[orb] = np.arange(r)
X = np.flatnonzero(rel[lab]>=0).astype(np.uint32)
assert len(X)==degree
T = np.zeros((r,r,r),np.int64)
star = []
for j,i in enumerate(orb):
    back = product(rev(words[i]))
    assert act(back,np.uint32(roots[i]))==root
    star.append(int(rel[lab[act(back,np.uint32(root))]]))
    for start in range(0,degree,1<<18):
        x = X[start:start+(1<<18)]
        a = rel[lab[act(back,x)]].astype(np.int32)
        b = rel[lab[x]]
        assert a.min()>=0
        T[:,j,:] += np.bincount(a*r+b,minlength=r*r).reshape(r,r)
assert all(star[star[i]]==i for i in range(r))
assert np.all(T.sum(axis=2)==np.array([sizes[i] for i in orb])[:,None])
comm = all(np.array_equal(T[i]@T[j],T[j]@T[i]) for i,j in combinations(range(r),2))
print("Exact orbital algebra commutative:",comm,flush=True)

def cert(B,C):
    d=len(B); k=B[0]; b=B+[0]; c=[0]+C; x=sp.Symbol("x")
    a=[k-b[j]-c[j] for j in range(d+1)]
    def Q(v): return sp.Poly(v,x,domain=sp.QQ)
    f,g=Q(1),Q(x-a[0])
    for j in range(1,d+1):
        f,g=g,Q(x-a[j])*g-b[j-1]*c[j]*f
    R=sorted((l,r,h) for h,e in g.factor_list()[1] for (l,r),m in
             h.intervals(eps=sp.Rational(1,10**9)))
    assert len(R)==d+1 and R[-1][:2]==(k,k) and all(R[j][1]<R[j+1][0] for j in range(d))
    l,r,h=R[-2]; u=[Q(1),Q(x/k)]
    for j in range(1,d):
        u.append(((Q(x-a[j])*u[j]-c[j]*u[j-1]).mul_ground(sp.Rational(1,b[j]))).rem(h))
    def D(i,j):return (i*i*(1-u[j])-j*j*(1-u[i])).rem(h)
    def sign(q):
        if q.is_zero:return 0
        L,R=l,r
        while True:
            lo=hi=0
            for v in q.all_coeffs():
                pr=(lo*L,lo*R,hi*L,hi*R)
                lo,hi=min(pr)+v,max(pr)+v
            if lo>0:return 1
            if hi<0:return -1
            L,R=h.refine_root(L,R,eps=(R-L)/4)
    return (str(h.as_expr()),str((l,r)),[(i,str(D(i,d-1).as_expr()),sign(D(i,d-1)),
            str(D(i,d).as_expr()),sign(D(i,d))) for i in range(d//2+1,d-1)])

if comm and r>=6:
    blocks=[tuple(sorted({i,star[i]})) for i in range(1,r) if i<=star[i]]
    moves=[T[list(bb)].sum(axis=0) for bb in blocks]
    counts=Counter(); found=[]; rejects=[]
    def visit(A,start,chosen):
        dist=[-1]*r; dist[0]=0; q=[0]
        for j in q:
            for t in np.flatnonzero(A[j]):
                if dist[t]<0:
                    dist[t]=dist[j]+1
                    q.append(int(t))
        d=max(dist)
        if len(q)==r and d<=4:
            counts["d<=4"]+=1<<(len(blocks)-start)
            return
        if len(q)<r:
            counts["disconnected"]+=1
        else:
            counts["d="+str(d)]+=1
            B=[]; C=[]
            for j in range(d+1):
                lay=np.flatnonzero(np.array(dist)==j)
                vals=A[lay]@np.array([[int(v==k) for k in (j-1,j,j+1)] for v in dist],np.int64)
                if np.any(vals!=vals[0]):
                    rejects.append((chosen,j,np.unique(vals,axis=0).tolist()))
                    break
                if j:C.append(int(vals[0,0]))
                if j<d:B.append(int(vals[0,2]))
            else:
                found.append(([roots[orb[t]] for k in chosen for t in blocks[k]],B,C,cert(B,C)))
        for j in range(start,len(blocks)):
            visit(A+moves[j],j+1,chosen+(j,))
    visit(np.zeros((r,r),np.int64),0,())
    assert sum(counts.values())==1<<len(blocks)
    print("EXHAUSTED; transpose blocks",blocks,"counts including empty",dict(counts),
          "DR survivors",found,"rejections",rejects,flush=True)
```
