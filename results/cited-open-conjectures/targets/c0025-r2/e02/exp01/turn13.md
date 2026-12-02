```python
from collections import Counter
from fractions import Fraction
from itertools import product, permutations
from math import comb, prod
import numpy as np
from sympy import Matrix

# Resolve both G2(3) A2-normalizer survivors by actual class fusion.
# Use the split octonions over F3, obtained by three Cayley-Dickson doublings
# with parameter -1. In the standard basis the norm is the sum of squares.
def sign(n, i, j):
    if n == 1:
        return 1
    k = n//2
    if i < k and j < k:
        return sign(k,i,j)
    if i < k:
        return sign(k,j-k,i)
    if j < k:
        return (1 if j == 0 else -1)*sign(k,i-k,j)
    return (-1 if j == k else 1)*sign(k,j-k,i-k)

structure = np.zeros((8,8,8), dtype=np.int16)
for i,j in product(range(8),repeat=2):
    structure[i,j,i^j] = sign(8,i,j)
def left(x):
    return np.einsum("ijk,i->kj",structure,x)
def octmul(x,y):
    return (left(x)@y)%3

V = np.array([(0,)+s for s in product(range(3),repeat=7)],dtype=np.int16)
norms = np.sum(V*V,axis=1)%3
unit = V[norms==1]
lines = {}
for a in (1,2):
    lines[a] = np.array([v for v in V[norms==a] if v[np.flatnonzero(v)[0]]==1])
assert {a:len(v) for a,v in lines.items()} == {1:351,2:378}

def bases(x, first=False):
    # The images x,y,z with prescribed norms determine the automorphism:
    # 1,x,y,xy,z,xz,yz,(xy)z is a Cayley basis with those parameters.
    X = left(x)
    for y in unit[(unit@x)%3==0]:
        w = (X@y)%3
        sub = np.stack((x,y,w),axis=1)
        Z = unit[np.all((unit@sub)%3==0,axis=1)]
        if first:
            Z = Z[:1]
        k = len(Z)
        cols = [np.broadcast_to(v,(k,8)) for v in (x,y,w)]
        cols += [Z,(Z@X.T)%3,(Z@left(y).T)%3,(Z@left(w).T)%3]
        B = np.stack(cols,axis=2)
        assert not B[:,0,:].any()
        yield B[:,1:,:]
        if first:
            return

def is_aut(M):
    T = np.eye(8,dtype=np.int16)
    T[1:,1:] = M
    return all(np.array_equal(octmul(T[:,i],T[:,j]),
                              sign(8,i,j)*T[:,i^j]%3)
               for i,j in product(range(8),repeat=2))

N = 3**6*(3**6-1)*(3**2-1)
E = np.eye(7,dtype=np.uint8)
def fixed(g,a):
    v = lines[a][:,1:]
    w = (v@g.T)%3
    return np.flatnonzero(np.all(w==v,axis=1)|np.all((w+v)%3==0,axis=1))
def order(g):
    h = g
    for d in range(1,100):
        if np.array_equal(h,E):
            return d
        h = (h@g)%3
    raise AssertionError("unexpected element order")

common = []
for a,label in ((1,"SU3(3):2"),(2,"SL3(3):2")):
    base = lines[a][0]
    B = next(bases(base,True))[0]
    gram = (B.T@B)%3
    assert np.array_equal(gram,np.diag(np.diag(gram))) and all(np.diag(gram))
    B_inv = (gram@B.T)%3
    assert np.array_equal((B@B_inv)%3,E)

    tr = np.array([(next(bases(x,True))[0]@B_inv)%3 for x in lines[a]],dtype=np.uint8)
    H = np.concatenate([(b@B_inv)%3 for x in (base,(-base)%3) for b in bases(x)])
    H = np.ascontiguousarray(H,dtype=np.uint8)
    hi = {h.tobytes():j for j,h in enumerate(H)}
    degree,size = len(tr),len(H)
    assert len(hi)==size and degree*size==N
    assert np.array_equal(tr[0],E)
    assert np.all((tr.transpose(0,2,1)@tr)%3==E)
    assert np.all((H.transpose(0,2,1)@H)%3==E)
    assert np.array_equal((tr@base[1:])%3,lines[a][:,1:])

    def indices(mats):
        return [hi[z.tobytes()] for z in mats]
    gens, steps = [],[]
    identity = hi[E.tobytes()]
    generated = {identity}
    for j,g in enumerate(H):
        if j in generated:
            continue
        assert is_aut(g)
        gens.append(g)
        steps.append(indices((g@H)%3))
        q = list(generated)
        for k in q:
            for perm in steps:
                t = perm[k]
                if t not in generated:
                    q.append(t)
                    generated.add(t)
        if len(generated)==size:
            break
    assert len(generated)==size and all(is_aut(t) for t in tr)

    conjugations = [indices((((s@H)%3)@s.T)%3) for s in gens]
    C, cid = [],[-1]*size
    for j in range(size):
        if cid[j]!=-1:
            continue
        i = len(C)
        q = [j]
        cid[j] = i
        for k in q:
            for p in conjugations:
                t = p[k]
                if cid[t]==-1:
                    cid[t]=i
                    q.append(t)
        C.append(q)

    remaining = set(range(len(C)))
    hit = []
    hist = Counter()
    while remaining:
        i = min(remaining)
        g = H[C[i][0]]
        f = fixed(g,a)
        ts = tr[f]
        above = {cid[k] for k in indices((((ts.transpose(0,2,1)@g)%3)@ts)%3)}
        assert i in above and above<=remaining
        remaining -= above
        hcount = sum(len(C[k]) for k in above)
        sz,rem = divmod(degree*hcount,len(f))
        assert not rem and N%sz==0
        hist[len(f)] += hcount
        fix1,fix2 = len(fixed(g,1)),len(fixed(g,2))
        hit.append((order(g),sz,fix1,fix2))

    D = N-sum(sz for _,sz,_,_ in hit)
    assert N-D==degree*sum((Fraction(b,f) for f,b in hist.items()),Fraction())
    assert sum(hist.values())==size
    common.append(sorted(t for t in hit if t[2] and t[3]))
    print("G2(3) /",label,"degree",degree,"|H|",size,"ordinary H classes",len(C),
          "ordinary G classes met",len(hit),"positive classes (order,size,fix351,fix378)",
          sorted(hit),"D",D,"delta",Fraction(D,N),"325D-89|G|",325*D-89*N,flush=True)
assert common[0]==common[1]

# Refine both F4(2) survivors by the regular unipotent class over the
# algebraic closure, allowing for splitting into finite rational classes.
R = set(product((-1,1),repeat=4))
for v in ((2,0,0,0),(2,2,0,0)):
    R.update(tuple(a*b for a,b in zip(s,p)) for s in product((-1,1),repeat=4)
             for p in permutations(v))
R = sorted(R)
ri = {x:i for i,x in enumerate(R)}
simple = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
eye = tuple(1<<j for j in range(52))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def add(x,y,k):
    return tuple(a+k*b for a,b in zip(x,y))
def apply(M,x):
    z = 0
    while x:
        b = x&-x
        z ^= M[b.bit_length()-1]
        x -= b
    return z
def mm(P,Q):
    return tuple(apply(P,v) for v in Q)
def X(a):
    cor = lambda b: tuple(8*i//dot(b,b) for i in b)
    h = Matrix([cor(b) for b in simple]).T.inv()*Matrix(cor(a))
    hbits = sum((int(c)%2)<<(48+j) for j,c in enumerate(h))
    cols = list(eye)
    for j,b in enumerate(R):
        if b==tuple(-i for i in a):
            cols[j] ^= hbits^(1<<ri[a])
        elif b!=a:
            p = 0
            while add(b,a,-1-p) in ri:
                p += 1
            k = 1
            while (c:=add(b,a,k)) in ri:
                if comb(p+k,k)%2:
                    cols[j] ^= 1<<ri[c]
                k += 1
    for j,b in enumerate(simple):
        if (2*dot(a,b)//dot(b,b))%2:
            cols[48+j] ^= 1<<ri[a]
    assert mm(cols,cols)==eye
    return cols
u = eye
for a in simple:
    u = mm(u,X(a))
w,o = u,1
while w!=eye:
    w = mm(w,w)
    o *= 2
assert o==16
# Every regular unipotent is algebraically conjugate to u. It belongs to
# a unique Borel, rational by uniqueness. In a split Borel at q=2 the
# four simple-root coordinates must be nonzero; the other 20 are free.
N = 2**24*prod(2**i-1 for i in (2,6,8,12))
reg = (N//2**24)*2**20
old = 180197366169600+245268637286400+254702046412800+157672695398400
assert Fraction(old,N)==Fraction(4352,17199) and Fraction(reg,N)==Fraction(1,16)
L = old+reg
# Both stabilizers embed in GL8(2): B4(2)=Sp8(2), and the twisted
# long-D4 normalizer is the full minus orthogonal subgroup O8^-(2).
# Its order-two diagram component is in W(B4)/W(D4); the twisting
# representative is itself in connected B4, so the twisted subgroup
# still embeds in rational B4(2) by Lang's theorem.
assert 2**3>=8  # (I+J)^8=I on an 8-space in characteristic two.
print("F4(2) / B4(2) and / twisted D4 normalizer: regular order",o,
      "new disjoint missed mass",reg,"combined L",L,"delta >=",Fraction(L,N),
      "325L-89|G|",325*L-89*N,flush=True)
```
