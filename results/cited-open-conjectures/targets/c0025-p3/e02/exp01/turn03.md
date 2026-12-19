```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import prod
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

N = 17971200
zeros = {"3A":166400, "6A":1497600, "12A":1497600, "12B":1497600,
         "13A":1382400, "13B":1382400}
D = sum(zeros.values())
print("q=2 derived, degree 1755: zero columns", zeros, "D", D,
      "delta", Fraction(D,N), "325D-89|G|", 325*D-89*N, flush=True)

I = np.eye(4, dtype=int)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
s = [I - np.outer(I[i], A[i]) for i in range(4)]
F = I[::-1] @ np.diag([1,1,2,2])
assert np.array_equal(F @ F, 2*I)
assert all(np.array_equal(F @ s[i], s[3-i] @ F) for i in range(4))

def key(w):
    return tuple(map(int,w.flat))

def orbit(w, steps):
    todo, seen = [w], {key(w)}
    for t in todo:
        for u in steps(t):
            k = key(u)
            if k not in seen:
                seen.add(k)
                todo.append(u)
    return todo

W = orbit(I, lambda w: (w @ r for r in s))
J = {key(v) for v in orbit(I, lambda w: (w @ r for r in s[1:3]))}
assert (len(W),len(J)) == (1152,8)
seen, classes, U = set(), [], []
for w in W:
    if key(w) in seen:
        continue
    C = orbit(w, lambda t: (s[i] @ t @ s[3-i] for i in range(4)))
    keys = {key(u) for u in C}
    assert not keys & seen
    seen |= keys
    meets = bool(J & keys)
    classes.append((w,len(C),meets))
    if meets:
        U.extend(C)
assert len(seen) == 1152

# A lattice is a tuple of columns (characters annihilating the subgroup).
# Saturate at 2 only: multiplication by 2 is invertible on our torus.
def cols(M):
    return tuple(tuple(map(int,c)) for c in zip(*M.tolist())) if M.cols else ()

def matrix(L):
    return sp.Matrix(L).T if L else sp.zeros(4,0)

@lru_cache(None)
def canon(L):
    H = hermite_normal_form(matrix(L))
    while H.cols:
        piv = {}
        for j in range(H.cols):
            mask = sum((int(H[i,j]) % 2) << i for i in range(4))
            comb = 1 << j
            while mask and mask.bit_length() in piv:
                b,z = piv[mask.bit_length()]
                mask ^= b
                comb ^= z
            if mask:
                piv[mask.bit_length()] = (mask,comb)
            else:
                v = sum((H[:,i] for i in range(H.cols) if comb >> i & 1),sp.zeros(4,1))/2
                H = hermite_normal_form(H.row_join(v.applyfunc(int)))
                break
        else:
            break
    return cols(H)

@lru_cache(None)
def join(L,K):
    if L == K:
        return L
    return canon(tuple(sorted(set(L) | set(K))))

def val(p,a):
    return sum(c*a**i for i,c in enumerate(p))

def compile_class(w, size, meets):
    Q = sp.Matrix(w @ F)
    @lru_cache(None)
    def term(L):
        H = matrix(L)
        basis = H.T.nullspace()
        if basis:
            B = sp.Matrix.hstack(*basis)
            rows = list(B.T.rref()[1])
            C = B[rows,:].inv() * (Q*B)[rows,:]
            assert B*C == Q*B
            p = tuple(map(int,C.charpoly().all_coeffs()))
            if p[-1] < 0:
                p = tuple(-x for x in p)
        else:
            p = (1,)
        # |ker on the finite component group| is periodic in 2^m mod t.
        sn = smith_normal_form(H,domain=sp.ZZ) if L else H
        t = abs(prod(int(sn[i,i]) for i in range(len(L))))
        a, seen_res, cycle = 2, set(), []
        while a % t not in seen_res:
            seen_res.add(a % t)
            h = hermite_normal_form(H.row_join((a*Q-sp.eye(4)).T))
            total = abs(int(h.det()))
            tors, rem = divmod(total,val(p,a))
            assert rem == 0 and tors > 0 and t % tors == 0
            cycle.append(tors)
            a *= 2
        assert a % t == 2 % t
        for d in range(1,len(cycle)+1):
            if len(cycle)%d == 0 and cycle == cycle[:d]*(len(cycle)//d):
                return p,tuple(cycle[:d])
    den,cycle = term(())
    assert cycle == (1,)
    if meets:
        return den, {}
    wi = np.array(sp.Matrix(w).inv()).astype(int)
    # On T_w, membership in T_u is equivalent to (u w^-1 - I)y=0.
    # Since aQy=y, annihilator equations can be closed under Q^T.
    @lru_cache(None)
    def close(L):
        while True:
            K = join(L,cols(Q.T*matrix(L)))
            if K == L:
                return K
            L = K
    restrictions = {close(canon(tuple(map(tuple,(u @ wi-I).tolist())))) for u in U}
    assert () not in restrictions
    inc = {():1}
    for R in sorted(restrictions,key=lambda L:(len(L),L)):
        nxt = Counter(inc)
        for L,c in inc.items():
            nxt[join(L,R)] -= c
        inc = {L:c for L,c in nxt.items() if c}
    terms = Counter()
    for L,c in inc.items():
        terms[term(L)] += c
    return den, {k:v for k,v in terms.items() if v}

compiled = []
for k,(w,size,meets) in enumerate(classes):
    den,terms = compile_class(w,size,meets)
    compiled.append((size,den,terms))
    print("type",k,"weight",size,"Levi",meets,"den",den,
          "numerator terms (poly asc, torsion cycle from m=1):",terms,flush=True)
assert sum(sz for sz,_,_ in compiled) == 1152
for m in range(1,7):
    a = 2**m
    delta = Fraction()
    for size,den,terms in compiled:
        good = sum(c*val(p,a)*cycle[(m-1)%len(cycle)] for (p,cycle),c in terms.items())
        all_t = val(den,a)
        assert 0 <= good <= all_t
        delta += Fraction(size*good,1152*all_t)
    q = 2*a*a
    G = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
    D = delta*G
    assert D.denominator == 1
    print("q",q,"delta",delta,"325D-89|G|",325*D-89*G)
```
