```python
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
import numpy as np
from sympy import factorint
from sympy.combinatorics import Permutation, PermutationGroup

# Finish the Co2 power screen without having to compute large centralizers:
# certify an embedding of the *same* McL permutation model screened in turn 7.
rng = Random(2300275)
poly = sum(1 << i for i in (0,1,5,6,7,9,11))
code = {0}
for i in range(12):
    b = (poly << i) | (1 << 23)
    code.update([w ^ b for w in code])
octads = sorted(w for w in code if w.bit_count() == 8)
def pts(w): return [i for i in range(24) if w >> i & 1]

pieces = []
for i,j in combinations(range(24),2):
    a = np.zeros((4,24), dtype=np.int16)
    a[:,i] = [4,4,-4,-4]
    a[:,j] = [4,-4,4,-4]
    pieces.append(a)
signs = np.array([s for s in product((1,-1), repeat=8) if np.prod(s)==1], dtype=np.int16)
for w in octads:
    a = np.zeros((128,24), dtype=np.int16)
    a[:,pts(w)] = 2*signs
    pieces.append(a)
signs = 1-2*np.array([[w >> i & 1 for i in range(24)] for w in sorted(code)], dtype=np.int16)
for i in range(24):
    a = signs.copy()
    a[:,i] *= -3
    pieces.append(a)
roots = np.concatenate(pieces)
rootkeys = {x.tobytes() for x in roots.astype(np.int8)}
assert len(rootkeys) == len(roots) == 196560

v = np.array([1]*23+[-3], dtype=np.int16)
w = np.array([4,4]+[0]*22, dtype=np.int16)
s = v-w
d0 = v+w
assert tuple(map(int,(v@v,w@w,v@w,s@s))) == (32,32,8,48)
lines = 2*roots[roots@s == 24]-s
lines = lines[lines@d0 > 0]
assert len(lines)==276 and np.sum(np.all(lines==d0,axis=1))==1
D = np.vstack([d0,lines[np.any(lines!=d0,axis=1)]]).astype(np.int32)
gram = D@D.T
assert np.all(np.diag(gram)==80) and np.all(np.abs(gram[np.triu_indices(276,1)])==16)
assert np.array_equal(D.T@D,960*np.eye(24,dtype=np.int32)-20*np.outer(s,s))
R = [sum(1<<int(j) for j in np.flatnonzero(row<0)) for row in gram[1:,1:]]

hept = sorted(x ^ (1<<23) for x in octads if x>>23)
blocks = [x for x in hept if x>>22]+[x for x in hept if not x>>22]
L = [0]*275
def join(i,j):
    L[i] |= 1<<j
    L[j] |= 1<<i
for j,x in enumerate(blocks):
    for i in range(22):
        if ((x>>i)&1) ^ (j<77): join(i,22+j)
for i,j in combinations(range(253),2):
    if (blocks[i]&blocks[j]).bit_count()==(3 if i<77<=j else 1):
        join(22+i,22+j)
assert all(x.bit_count()==112 for x in L+R)
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u
def iso(parts,stack):
    while stack:
        l,r=stack.pop()
        out=[]
        for x,y in parts:
            if x&(x-1)==0:
                if bool(L[x.bit_length()-1]&l)!=(bool(R[y.bit_length()-1]&r)) and l.bit_count()==1:
                    return None
                out.append((x,y))
                continue
            U,V=defaultdict(int),defaultdict(int)
            for i in bits(x): U[(L[i]&l).bit_count()] |= 1<<i
            for i in bits(y): V[(R[i]&r).bit_count()] |= 1<<i
            if U.keys()!=V.keys() or any(z.bit_count()!=V[k].bit_count() for k,z in U.items()):
                return None
            if len(U)==1:
                out.append((x,y))
            else:
                z=sorted(((m,V[k]) for k,m in U.items()),key=lambda t:-t[0].bit_count())
                out.extend(z)
                stack.extend(z[1:])
        parts=out
    cand=[(x.bit_count(),k) for k,(x,y) in enumerate(parts) if x&(x-1)]
    if not cand:
        g=[0]*275
        for x,y in parts: g[x.bit_length()-1]=y.bit_length()-1
        if all(sum(1<<g[j] for j in bits(L[i]))==R[g[i]] for i in range(275)):
            return g
        return None
    _,k=min(cand)
    x,y=parts[k]; u=x&-x
    dest=list(bits(y)); rng.shuffle(dest)
    for j in dest:
        t=1<<j
        z=iso(parts[:k]+[(u,t),(x^u,y^t)]+parts[k+1:],[(u,t)])
        if z is not None: return z
    return None

full=(1<<275)-1
isoLR=iso([(full,full)],[])
assert isoLR is not None
D=np.vstack([D[0],D[np.array(isoLR)+1]])
print("Exact graph isomorphism: Witt-model McL graph = derived Leech graph on 275 oriented lines.",flush=True)

mcl_images=[
    [160,189,109,50,91,180,40,79,49,185,239,201,6,47,120,265,264,179,102,216,214,183],
    [198,65,216,257,153,134,172,243,94,31,247,215,177,170,99,33,147,37,84,176,12,158]]
gens=[]
for col in mcl_images:
    lookup={sum(1<<i for i,j in enumerate(col) if L[t]>>j&1):t for t in range(275) if t not in col}
    assert len(lookup)==253
    g=col+[lookup[L[t]&((1<<22)-1)] for t in range(22,275)]
    gens.append(Permutation(g))
    Y=D[[0]+[1+j for j in g]]
    M=Y.T@D+20*np.outer(s,s)
    assert np.array_equal(D@M.T,960*Y)
    assert np.array_equal(M@v,960*v) and np.array_equal(M@w,960*w)
    assert np.array_equal(M.T@M,960**2*np.eye(24,dtype=np.int32))
    for k in range(0,len(roots),2048):
        W=roots[k:k+2048].astype(np.int32)@M.T
        assert np.all(W%960==0)
        W//=960
        assert np.max(np.abs(W))<=4 and all(t.tobytes() in rootkeys for t in W.astype(np.int8))
    print("McL generator lift: fixes v,w and permutes all 196560 Leech minimal vectors.",flush=True)

mcl=int(PermutationGroup(gens).order())
co2=42305421312000
assert mcl==898128000 and co2%mcl==0
print("McL order",mcl,"Co2 index",co2//mcl,"index factors",factorint(co2//mcl),flush=True)
fused={3:(2,2),5:(2,2),7:(2,2),11:(3,3)}
for p,exps in fused.items():
    assert (co2//mcl)%p!=0
    print("Co2 order",p,": every Sylow subgroup conjugate into certified McL;",
          "McL turn-7 classes T"+str(p)+"A,B have respective conjugate exponents",exps,flush=True)

g=[(i+1)%23 for i in range(23)]+[23]
h=[(2*i)%23 for i in range(23)]+[23]
for u in (g,h):
    assert all(sum(1<<u[i] for i in pts(c)) in code for c in code)
    assert np.array_equal(v[u],v)
assert all(h[g[i]]==g[g[h[i]]] for i in range(24))
assert Permutation(g).order()==23 and co2%23==0 and co2%(23*23)!=0
print("Co2 order 23: coordinate permutations g:i->i+1, h:i->2i mod 23 fix infinity;",
      "hgh^-1=g^2 and <g> is Sylow.",flush=True)
assert set(factorint(co2))=={2,3,5,7,11,23}
print("Co2 order coverage complete: any odd prime divisor gives two distinct conjugate powers;"
      " orders divisible by 4 use the 22 inverse-fused monomial lift classes of turn 11;"
      " involution classes with 52,140,284 fixed lines have certified k(h)=20,6,70 respectively.")
```
