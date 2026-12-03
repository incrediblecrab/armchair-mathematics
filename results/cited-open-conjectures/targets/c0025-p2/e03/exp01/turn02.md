```python
from pathlib import Path
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations
from math import lcm
import random
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from sympy.combinatorics import Permutation, PermutationGroup

I = tuple(range(24))
ALL = (1 << 24) - 1
def mask(pos):
    return sum(1 << i for i in pos)
def permword(p, w):
    return mask(p[i] for i in I if w >> i & 1)
def compose(p, q):
    return tuple(p[j] for j in q)
def cycles(p):
    seen = set()
    out = []
    for i in I:
        if i not in seen:
            c = []
            while i not in seen:
                seen.add(i)
                c.append(i)
                i = p[i]
            out.append(c)
    return out

shift = tuple((i+1) % 23 for i in range(23)) + (23,)
inv = tuple(23 if i == 0 else (-pow(i, -1, 23)) % 23 for i in range(23)) + (0,)
b = list(I)
for c in [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]:
    for x,y in zip(c,c[1:]+c[:1]):
        b[x-1] = y-1
b = tuple(b)
gens = [shift, inv, b]
for exps in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
    rows = []
    for i in range(12):
        w = mask(i+j for j in exps)
        rows.append(w | ((w.bit_count() & 1) << 23))
    words = [0]
    for w in rows:
        words += [x ^ w for x in words]
    code = set(words)
    if all(permword(p,w) in code for p in gens for w in rows):
        break
else:
    raise ValueError("M24 generators and Golay code conventions disagree")
M = PermutationGroup([Permutation(list(p)) for p in gens])
assert M.order() == 244823040
assert Counter(w.bit_count() for w in words) == {0:1,8:759,12:2576,16:759,24:1}

rng = random.Random(224)
p = I
representatives = {}
for step in range(100000):
    p = compose(rng.choice(gens),p)
    cs = cycles(p)
    n = lcm(*(len(c) for c in cs))
    for k in range(1,n+1):
        if n % k:
            continue
        a = list(I)
        for c in cs:
            for j,i in enumerate(c):
                a[i] = c[(j+k) % len(c)]
        key = tuple(sorted(map(len,cycles(a))))
        representatives.setdefault(key,tuple(a))
    if len(representatives) == 21:
        break
assert len(representatives) == 21
masses = {}
for key,p in representatives.items():
    n = lcm(*key)
    # The ATLAS pairs 7AB, 14AB, 15AB, 21AB, 23AB are coprime powers.
    mult = 2 if n in (7,14,15,21,23) else 1
    cent = M.order() if n == 1 else M.centralizer(Permutation(list(p))).order()
    masses[p] = F(mult,int(cent))
assert sum(masses.values()) == 1
print("M24: 21 rational classes; exact total mass 1",flush=True)

E = np.eye(24,dtype=np.int64)
bit = np.arange(24,dtype=np.int64)
def bits(w):
    return (w >> bit) & 1
o = np.ones(24,dtype=np.int64)
o[0] = -3
cols = [o] + [2*bits(w) for w in rows] + [4*(E[i]-E[-1]) for i in range(23)] + [8*E[-1]]
S = hermite_normal_form(sp.Matrix(np.column_stack(cols)))
assert S.det() == 8**12
B = np.array(S,dtype=np.int64)
T = np.array(8*S.inv(),dtype=np.int64)
assert np.array_equal(T @ B,8*E)
gram = (B.T @ B)//8
def q(w):
    z = bits(w)
    return int(z @ gram @ z)//2 % 2

# Index the three nonzero Co1 orbits in Lambda/2Lambda by min-norm type.
low = np.arange(4096,dtype=np.int32)
par = np.array([i.bit_count()%2 for i in range(4096)],dtype=np.uint8)
ql = np.array([q(int(i)) for i in low],dtype=np.uint8)
types = np.empty(1<<24,dtype=np.uint8)
for hi in range(4096):
    z = bits(hi<<12)
    cross = int((1<<bit[:12]) @ ((gram[:12] @ z) & 1))
    types[hi<<12:(hi+1)<<12] = 4-(ql ^ q(hi<<12) ^ par[low & cross])
weights = 1 << bit
def mark_min(X):
    V = np.array(X,dtype=np.int64) @ T.T
    assert not (V % 8).any()
    ids = ((V//8) & 1) @ weights
    assert (types[ids] != 3).all()
    types[ids] = 2
for i,j in combinations(I,2):
    mark_min([4*(E[i]+E[j]),4*(E[i]-E[j])])
for w in words:
    if w.bit_count() == 8:
        ix = [i for i in I if w>>i & 1]
        sign = np.array([[1-2*(s>>j&1) for j in range(8)]
                         for s in range(128) if s.bit_count()%2 == 0])
        X = np.zeros((len(sign),24),dtype=np.int64)
        X[:,ix] = 2*sign
        mark_min(X)
odd = np.array([1-2*bits(w) for w in words])
for i in I:
    X = odd.copy()
    X[:,i] *= -3
    mark_min(X)
types[0] = 0
counts = np.bincount(types,minlength=5)
assert tuple(counts[[2,3,4]]) == (98280,8386560,8292375)
print("Leech orbit degrees:",counts[[2,3,4]].tolist(),flush=True)

def kernel(images):
    piv = {}
    basis = []
    for j,u in enumerate(images):
        v = int(u) ^ (1<<j)
        x = 1<<j
        while v and v.bit_length() in piv:
            t,a = piv[v.bit_length()]
            v ^= t
            x ^= a
        if v:
            piv[v.bit_length()] = v,x
        else:
            basis.append(x)
    return basis
def fixed_by(p,s):
    A = T @ ((1-2*bits(s))[:,None]*B[np.argsort(p)])
    assert not (A%8).any()
    basis = kernel(weights @ ((A//8)&1))
    if len(basis) == 24:
        return tuple(map(int,counts[[2,3,4]]))
    ix = np.zeros(1<<len(basis),dtype=np.int32)
    for j,x in enumerate(basis):
        ix[1<<j:2<<j] = ix[:1<<j] ^ x
    a = np.bincount(types[ix],minlength=5)
    return tuple(map(int,a[[2,3,4]]))

# Conjugation by diagonal signs changes s by (1-p)C. Global sign acts
# trivially on Lambda/2Lambda, so divide out <all-ones> as well.
dist = defaultdict(F)
lift_reps = []
for p,mu in masses.items():
    if p == I:
        sign_reps = [(next(w for w in words if w.bit_count()==k),F(m,4096))
                     for k,m in [(0,2),(8,1518),(12,2576)]]
    else:
        sub = {0,ALL}
        for w in rows:
            v = w ^ permword(p,w)
            sub.update([x^v for x in sub])
        rest = code.copy()
        sign_reps = []
        while rest:
            w = min(rest)
            rest.difference_update(x^w for x in sub)
            sign_reps.append((w,F(len(sub),4096)))
    assert sum(a for _,a in sign_reps) == 1
    for s,a in sign_reps:
        f = fixed_by(p,s)
        assert f[2] > 0
        dist[f] += mu*a
        lift_reps.append((p,s,f,mu*a))
assert sum(dist.values()) == 1
# A G-class hitting H occurs with H-mass equal to its G-mass times fix_H.
in_G = {f:a/f[2] for f,a in dist.items()}
delta = 1-sum(in_G.values())
print("Co1/(2^11:M24): exact delta =",delta,
      "325A-89B =",325*delta.numerator-89*delta.denominator)
for j,H in [(1,"Co3"),(0,"Co2")]:
    lower = sum(a for f,a in in_G.items() if f[j]==0)
    print("Co1/"+H,"exact contribution from classes fixing a frame =",lower,
          "unclassified mass =",delta)

import pickle
with Path("leech224-cache.pkl").open("xb") as file:
    pickle.dump((gens,rows,words,B,T,types,lift_reps),file,protocol=5)
```
