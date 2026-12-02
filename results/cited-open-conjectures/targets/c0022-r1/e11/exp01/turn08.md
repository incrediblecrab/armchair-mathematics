```python
from collections import Counter
from itertools import combinations
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

# Co1/Co3: pairs {t,-t} of norm-six vectors, represented in L/2L.
N = 1 << 24
I = np.arange(24, dtype=np.int64)
U = (1 << I).astype(np.uint32)
P = sum(1 << j for j in (0,1,5,6,7,9,11))
C = [0]
for j in range(12):
    C += [w ^ (P << j) for w in C]
C = [w | ((w.bit_count() & 1) << 23) for w in C]
O = sorted(w for w in C if w.bit_count() == 8)

def echelon(words):
    E = {}
    for w in words:
        while w:
            j = (w & -w).bit_length()-1
            if j not in E:
                E[j] = w
                break
            w ^= E[j]
    return E

E = echelon(C)
assert len(O) == 759 and len(echelon(O)) == len(E) == 12
B = np.zeros((24,24), dtype=np.int64)
B[0] = 1
B[0,23] = -3
for j in range(1,23):
    if j in E:
        B[j] = 2*((E[j] >> I) & 1)
    else:
        B[j,[j,23]] = 4
B[23,23] = 8

def encode(v):
    v = v.copy()
    z = np.zeros(len(v),np.uint32)
    for j in range(24):
        assert np.all(v[:,j] % B[j,j] == 0)
        q = v[:,j]//B[j,j]
        z |= (q.astype(np.uint32)&1) << np.uint32(j)
        v -= q[:,None]*B[j]
    assert not v.any()
    return z

def lut(m):
    T = np.zeros((3,256),np.uint32)
    for i in range(1,256):
        a = i & -i
        T[:,i] = T[:,i-a] ^ m[a.bit_length()-1::8]
    return T

def act(t,z):
    return t[0,z&255] ^ t[1,(z>>8)&255] ^ t[2,z>>16]

def inverse(m):
    rows = [int(x) | (1 << (24+j)) for j,x in enumerate(m)]
    for j in range(24):
        k = next(k for k in range(j,24) if rows[k]>>j&1)
        rows[j],rows[k] = rows[k],rows[j]
        for k in range(24):
            if k!=j and rows[k]>>j&1:
                rows[k] ^= rows[j]
    assert [z & (N-1) for z in rows] == list(map(int,U))
    return np.array([z>>24 for z in rows],np.uint32)

mg = [list(bytes.fromhex(t)) for t in (
    '0102030405060708090a0b0c0d0e0f101112131415160017',
    '17160b0f1109130d14051002150712030a040e06080c0100',
    '0010030802130d0e0904050a010c1115060f12140b071617')]
M = PermutationGroup([Permutation(g,size=24) for g in mg])
M23 = M.stabilizer(23)
assert M.order()==244823040 and M23.order()==10200960
def monomial(g):
    return encode(B[:,np.argsort(g)])
mats = [monomial(g) for g in mg]
mats.append(encode(B*(1-2*((O[0]>>I)&1))))
T0 = (3 << 22) | 3
J = np.array([[j for j in range(24) if t>>j&1] for t in
              [T0]+[T0^w for w in O if (T0&w)==T0]])
assert J.shape==(6,4) and len(set(J.ravel()))==24
v = B[:,J]
sums = v.sum(axis=2)
assert np.all(sums%2==0)
w = sums[:,:,None]//2-v
w[:,0,:] *= -1
v = np.empty_like(B)
v[:,J] = w
mats.append(encode(v))
fg = [lut(m) for m in mats]
ig = [lut(inverse(m)) for m in mats]
assert all(np.array_equal(act(a,act(b,U)),U) for a,b in zip(ig,fg))

frame = np.uint32(encode(B[23:24])[0])
t = np.ones((1,24),np.int64)
t[0,23] = 5
root = np.uint32(encode(t)[0])
assert np.sum(t*t)==48 and root==(frame^1)
small = []
K = PermutationGroup([Permutation(list(range(24)))])
for g in M23.generators:
    if not K.contains(g):
        small.append(g)
        K = PermutationGroup(small)
assert K.order()==M23.order()
hs = [lut(monomial([g(i) for i in range(24)])) for g in small]
assert all(act(h,root)==root and act(h,frame)==frame for h in hs)

def fill(mark,base,gs,record=False,label=0):
    assert mark[base]==255
    mark[base] = 254 if record else label
    front = np.array([base],np.uint32)
    total = 0
    while len(front):
        total += len(front)
        new = []
        for j,h in enumerate(gs):
            for start in range(0,len(front),1<<18):
                z = act(h,front[start:start+(1<<18)])
                z = z[mark[z]==255]
                if len(z):
                    mark[z] = j if record else label
                    new.append(z)
        if not new:
            break
        front = np.concatenate(new)
    return total

by = np.full(N,255,np.uint8)
n = fill(by,root,fg,record=True)
X = np.flatnonzero(by!=255).astype(np.uint32)
co1 = 4157776806543360000
assert n==len(X)==8386560 and co1//n==495766656000
print("Co1 norm-six pair orbit:",n,flush=True)

def path(z):
    p = []
    while z!=root:
        j = int(by[z])
        assert j<len(fg)
        p.append(j+1)
        z = act(ig[j],z)
    return p[::-1]

def rev(p):
    return [-j for j in reversed(p)]

def product(p):
    m = U.copy()
    for j in p:
        m = act(fg[j-1] if j>0 else ig[-j-1],m)
    return lut(m)

# M23 fixes both the frame and root. Certify the full root stabilizer
# by a lower bound |M23| * |frame orbit| meeting |Co1| / n exactly.
rng = np.random.default_rng(81462)
target,rem = divmod(co1,n*M23.order())
assert rem==0 and target==48600
for trial in range(31):
    tmp = np.full(N,255,np.uint8)
    length = fill(tmp,frame,hs)
    del tmp
    assert length<=target
    if length==target:
        break
    z = rng.choice(X)
    j = int(rng.integers(len(fg)))
    p = path(z)+[j+1]+rev(path(act(fg[j],z)))
    h = product(p)
    assert act(h,root)==root
    hs.append(h)
else:
    raise RuntimeError("root stabilizer order not certified")
print("Co3 order certificate:",M23.order(),"*",length,"=",co1//n,
      "; added Schreier generators",trial,flush=True)

lab = np.full(N,255,np.uint8)
reps = [root]
sizes = [fill(lab,root,hs,label=0)]
while True:
    todo = X[lab[X]==255]
    if not len(todo):
        break
    rep = todo[0]
    del todo
    sizes.append(fill(lab,rep,hs,label=len(reps)))
    reps.append(rep)
r = len(reps)
assert sum(sizes)==n
print("Co1/Co3 degree",n,"rank",r,"subdegrees",sizes,flush=True)

T = np.zeros((r,r,r),np.int64)
star = []
for j,y in enumerate(reps):
    back = product(rev(path(y)))
    assert act(back,y)==root
    star.append(int(lab[act(back,root)]))
    for start in range(0,n,1<<18):
        x = X[start:start+(1<<18)]
        a = lab[act(back,x)].astype(np.int32)
        assert np.all(a<r)
        T[:,j,:] += np.bincount(a*r+lab[x],minlength=r*r).reshape(r,r)
assert all(star[star[i]]==i for i in range(r))
assert np.array_equal(T[0],np.eye(r,dtype=np.int64))
assert np.all(T.sum(axis=2)==np.array(sizes)[:,None])
comm = all(np.array_equal(T[i]@T[j],T[j]@T[i]) for i,j in combinations(range(r),2))
print("Commutative:",comm,"transpose map:",star,flush=True)

def certificate(B,C):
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
    return (str(h.as_expr()),str((l,r)),
            [(i,str(D(i,d-1).as_expr()),sign(D(i,d-1)),
              str(D(i,d).as_expr()),sign(D(i,d))) for i in range(d//2+1,d-1)])

if comm and r>=6:
    blocks=[tuple(sorted({i,star[i]})) for i in range(1,r) if i<=star[i]]
    moves=[T[list(bb)].sum(axis=0) for bb in blocks]
    counts=Counter(); found=[]; rejects=[]
    def visit(A,start,chosen):
        dist=[-1]*r; dist[0]=0; q=[0]
        for j in q:
            for v in np.flatnonzero(A[j]):
                if dist[v]<0:
                    dist[v]=dist[j]+1
                    q.append(int(v))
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
                found.append(([int(reps[t]) for k in chosen for t in blocks[k]],
                              B,C,certificate(B,C)))
        for j in range(start,len(blocks)):
            visit(A+moves[j],j+1,chosen+(j,))
    visit(np.zeros((r,r),np.int64),0,())
    assert sum(counts.values())==1<<len(blocks)
    print("EXHAUSTED; transpose blocks",blocks,"counts including empty",dict(counts),
          "DR survivors",found,"rejections",rejects,flush=True)
```
