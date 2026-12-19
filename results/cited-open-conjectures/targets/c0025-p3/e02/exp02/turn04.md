```python
import itertools as it
import math
from collections import Counter
from fractions import Fraction as F
from random import Random
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

rng = Random(2471)
U = (1 << 24) - 1
I = tuple(range(24))
N = 2**21 * 3**9 * 5**4 * 7**2 * 11 * 13 * 23

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def span(B):
    a = [0]
    for b in B:
        a += [x ^ b for x in a]
    return a

def perm(x,p):
    return sum(1 << p[i] for i in bits(x))

def comp(p,q):
    return tuple(p[i] for i in q)

def shape(p):
    left = set(I)
    t = []
    while left:
        j = next(iter(left))
        n = 0
        while j in left:
            left.remove(j)
            j = p[j]
            n += 1
        t.append(n)
    return tuple(sorted(t))

g = sum(1 << i for i in (0,1,5,6,7,9,11))
B = [(g << i) | (1 << 23) for i in range(12)]
C = span(B)
Cset = set(C)
octs = [x for x in C if x.bit_count() == 8]
assert len(octs) == 759
O = octs[0]
A,V = list(bits(O)),list(bits(U^O))

def sig(v):
    W = [x for x in octs if x>>v&1 and (x&O).bit_count()==4]
    return {i:frozenset(x&O for x in W if x>>i&1) for i in V}

s0 = sig(V[0])
backs = [{s:i for i,s in sig(w).items()} for w in V]
tets = [sum(1<<i for i in t) for t in it.combinations(A,4)]

def octperm():
    while True:
        T = A.copy()
        rng.shuffle(T)
        part = dict(zip(A,T))
        m = {s:sum(1<<part[i] for i in bits(s)) for s in tets}
        back = rng.choice(backs)
        ims = {v:back.get(frozenset(m[t] for t in s0[v])) for v in V}
        if None not in ims.values():
            part.update(ims)
            p = tuple(part[i] for i in I)
            assert all(perm(x,p) in Cset for x in B)
            return p

rot = tuple((i+1)%23 for i in range(23))+(23,)
gens = [rot]+[octperm() for _ in range(5)]
data = [
 ((1,)*24,244823040,1), ((1,)*8+(2,)*8,21504,1), ((2,)*12,7680,1),
 ((1,)*6+(3,)*6,1080,1), ((3,)*8,504,1),
 ((2,)*4+(4,)*4,384,1), ((1,)*4+(2,)*2+(4,)*4,128,1), ((4,)*6,96,1),
 ((1,)*4+(5,)*4,60,1), ((1,1,2,2,3,3,6,6),24,1), ((6,)*4,24,1),
 ((1,)*3+(7,)*3,42,2), ((1,1,2,4,8,8),16,1), ((2,2,10,10),20,1),
 ((1,1,11,11),11,1), ((2,4,6,12),12,1), ((12,12),12,1),
 ((1,2,7,14),14,2), ((1,3,5,15),15,2), ((3,21),21,2), ((1,23),23,2)]
assert sum(F(k,c) for _,c,k in data)==1
reps = {shape(I):I}
p = I
for _ in range(60000):
    p = comp(rng.choice(gens),p)
    t = shape(p)
    if t not in reps:
        q = p
        while q != I:
            reps.setdefault(shape(q),q)
            q = comp(q,p)
    if len(reps)==len(data):
        break
assert set(reps)=={t for t,_,_ in data}
print("M24: all 21 shapes, including 2^12",flush=True)

e = np.eye(24,dtype=np.int64)
a0 = [np.ones(24,dtype=np.int64)-4*e[0],8*e[0]]
a0 += [4*(e[i]-e[0]) for i in range(1,24)]
a0 += [2*np.array([(x>>i)&1 for i in I]) for x in B]
ls = hermite_normal_form(Matrix(np.array(a0).T.tolist()))
L = np.array(ls,dtype=np.int64)
inv = np.array(8*ls.inv(),dtype=np.int64)
assert np.array_equal(inv@L,8*e)
Q = L.T@L//8
assert np.array_equal(8*Q,L.T@L)
pw = 1 << np.arange(24,dtype=np.int64)
typ = np.zeros(1<<24,dtype=np.uint8)
for i in I:
    n = 1<<i
    cross = sum(1<<j for j in range(i) if Q[j,i]%2)
    u = np.arange(n,dtype=np.uint32) & cross
    for k in (16,8,4,2,1):
        u ^= u>>k
    typ[n:2*n] = typ[:n] ^ (u&1) ^ ((Q[i,i]//2)%2)
typ = np.where(typ,3,4).astype(np.uint8)

def mark(rows):
    v = np.asarray(rows) @ inv.T
    assert not np.any(v%8)
    inds = ((v//8)&1) @ pw
    assert np.all(typ[inds]==4)
    typ[inds] = 2

mark([4*(e[i]+s*e[j]) for i in I for j in range(i) for s in (-1,1)])
for o in octs:
    ix = list(bits(o))
    v = np.zeros((64,24),dtype=np.int64)
    for j in range(64):
        v[j,ix] = 2*np.array([1]+[1-2*(j>>k&1) for k in range(6)]+[1-2*(j.bit_count()&1)])
    mark(v)
sgn = np.array([[1-2*(x>>i&1) for i in I] for x in C if not x&1],dtype=np.int64)
for i in I:
    mark(sgn*(1-4*e[i]))
typ[0] = 0
assert np.bincount(typ).tolist()==[1,0,98280,8386560,8292375]

def fixed(m):
    P = {}
    ker = []
    for i,x in enumerate((pw@((m-e)&1)).tolist()):
        y = 1<<i
        while x and x.bit_length() in P:
            a,b = P[x.bit_length()]
            x ^= a
            y ^= b
        if x:
            P[x.bit_length()] = (x,y)
        else:
            ker.append(y)
    vs = np.zeros(1<<len(ker),dtype=np.int32)
    for i,b in enumerate(ker):
        n = 1<<i
        vs[n:2*n] = vs[:n]^b
    return tuple(map(int,np.bincount(typ[vs],minlength=5)[2:5]))

def quot(p):
    P = {}
    for x in [U]+[b^perm(b,p) for b in B]:
        while x and x.bit_length() in P:
            x ^= P[x.bit_length()]
        if x:
            P[x.bit_length()] = x
    piv = sorted(P.items(),reverse=True)
    ct = Counter()
    for x in C:
        for i,b in piv:
            if x>>(i-1)&1:
                x ^= b
        ct[x] += 1
    if p == I:
        groups = {}
        for x,w in ct.items():
            k = min(x.bit_count(),24-x.bit_count())
            groups.setdefault(k,[x,0])[1] += w
        return dict(groups.values())
    return ct

def latmat(S):
    m = inv@S
    assert not np.any(m%8)
    return m//8

hist = Counter()
for t,c,k in data:
    p = reps[t]
    Lp = L[np.argsort(p)]
    for x,w in quot(p).items():
        eps = np.array([1-2*(x>>i&1) for i in I])
        f = fixed(latmat(eps[:,None]*Lp))
        assert f[2]>=1
        hist[f] += F(w*k,4096*c)
assert sum(hist.values())==1
mass = {f:v/f[2] for f,v in hist.items()}
assert all((N*v).denominator==1 for v in mass.values())
d = N*(1-sum(mass.values()))
print("frame: D, delta, 325D-89N",d,d/N,325*d-89*N,flush=True)
for j in (0,1):
    inc = 1-sum(f[j]*v for f,v in mass.items())
    pos = sum(v for f,v in mass.items() if f[j])
    lo = 1-pos-inc
    print("type",j+2,"covered positive mass",pos,"remaining incidence",inc,
          "exact lower bound delta",lo,"margin lower bound",N*(325*lo-89),flush=True)

T = tets[0]
sext = [T]+[T^o for o in octs if T&o==T]
assert len(sext)==6 and sum(sext)==U
X = 2*e.copy()
for b in sext:
    ix = list(bits(b))
    X[np.ix_(ix,ix)] -= 1
X[list(bits(T))] *= -1
m = inv@X@L
assert not np.any(m%16) and np.array_equal(X.T@X,4*e)
lib = [m//16]+[latmat(L[np.argsort(p)]) for p in gens]
for b in B:
    eps = np.array([1-2*(b>>i&1) for i in I])
    lib.append(latmat(eps[:,None]*L))
lib += [rng.choice(lib)@rng.choice(lib) for _ in range(64)]
assert all(np.array_equal(m.T@Q@m,Q) for m in lib)
unknown = Counter()
m = e
for _ in range(35000):
    m = m@rng.choice(lib)
    f = fixed(m)
    if not f[2] and (f[0] or f[1]):
        u = m
        for o in range(1,151):
            if abs(np.trace(u))==24:
                break
            u = u@m
        else:
            raise ArithmeticError("projective order")
        unknown[f,o] += 1
print("frame-free positive patterns and projective orders (sample only):",sorted(unknown.items()))
```
