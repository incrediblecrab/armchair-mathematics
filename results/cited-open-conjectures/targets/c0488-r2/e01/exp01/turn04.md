```python
from itertools import product, combinations, combinations_with_replacement
from functools import reduce
from operator import xor
from collections import Counter
import sympy as sp

M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
inv = (0,1,3,2)
def first(p):
    return next((v for v in p if v), 0)
def norm(p):
    return tuple(M[inv[first(p)]][v] for v in p)
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
P = [p for p in product(range(4), repeat=5)
     if first(p) == 1 and sum(map(bool,p)) % 2 == 0]
idx = {p:i for i,p in enumerate(P)}
def mask(f):
    return sum(1 << i for i,p in enumerate(P) if f(p))
full = (1 << len(P))-1
D = [mask(lambda p: p[i] != 0) for i in range(5)]
off = [(None,0)]
for i,j in combinations(range(5),2):
    for a in range(1,4):
        def tr(p):
            z = M[a][M[p[i]][M[p[j]][p[j]]]]
            return z ^ M[z][z]
        off.append(((i,j,a),mask(tr)))

# Retain a sparse equation for each nontrivial restricted zero mask.
forms = {}
for d in sorted(range(32),key=lambda d:(d.bit_count(),d)):
    diag = tuple(bits(d))
    for edge,e in off:
        s = full ^ reduce(xor,(D[i] for i in diag),e)
        if s != full and s not in forms:
            forms[s] = (diag,edge)

mons = list(combinations_with_replacement(range(5),3))
rows = [[M[M[p[i]][p[j]]][p[k]] for i,j,k in mons] for p in P]
def kernel(s):
    A = [rows[i][:] for i in bits(s)]
    piv = []
    for c in range(35):
        h = len(piv)
        k = next((k for k in range(h,len(A)) if A[k][c]), None)
        if k is None:
            continue
        A[k],A[h] = A[h],A[k]
        A[h] = [M[inv[A[h][c]]][v] for v in A[h]]
        for k,r in enumerate(A):
            if k != h and r[c]:
                t = M[r[c]]
                A[k] = [u ^ t[v] for u,v in zip(r,A[h])]
        piv.append(c)
    K = []
    for j in range(35):
        if j not in piv:
            v = [0]*35
            v[j] = 1
            for i,c in enumerate(piv):
                v[c] = A[i][j]
            assert all(not reduce(xor,(M[t][u] for t,u in zip(v,rows[i])),0)
                       for i in bits(s))
            K.append(v)
    return K

xs = sp.symbols("x0:5")
z = sp.Symbol("w")
polymons = [xs[i]*xs[j]*xs[k] for i,j,k in mons]
def order(e):
    return (sum(e[:5]), tuple(-a for a in e[4::-1]), e[5])
def projdim(K):
    scalars = (0,1,z,z+1)
    eqs = [sum(scalars[a]*m for a,m in zip(v,polymons) if a) for v in K]
    G = sp.groebner(eqs+[z*z+z+1], *xs,z, modulus=2, order=order)
    supports = [sum(1 << i for i,a in enumerate(f.LM(order=G.order).exponents) if a)
                for f in G.polys]
    return max(s.bit_count() for s in range(64)
               if all(s & t != t for t in supports)) - 1

reps = [0x7ffff8007, 0x1ff8000001ff8007, 0x7700380e07700380e80]
for s in reps:
    supersets = sorted((t for t in forms if s & t == s),
                       key=lambda t:len(forms[t][0])+2*(forms[t][1] is not None))
    trio = next(q for q in combinations(supersets,3) if reduce(int.__and__,q) == s)
    lines = set()
    for i,j in combinations(bits(s),2):
        pts = [P[i],P[j]]+[norm(tuple(a ^ M[t][b] for a,b in zip(P[i],P[j])))
                             for t in range(1,4)]
        if all(p in idx and (s >> idx[p]) & 1 for p in pts):
            lines.add(tuple(sorted(pts)))
    K = kernel(s)
    dim = projdim(K)
    print("orbit rep, points, rank, kernel dimension, Groebner projective dimension:",
          hex(s),s.bit_count(),35-len(K),len(K),dim)
    print("triple (diagonal index set, upper entry (i,j,a) or None):",
          [forms[t] for t in trio])
    print("contained F4-lines, points on their union, spanning pair on one line:",
          len(lines),len(set().union(*lines)),min(lines)[:2],flush=True)
    assert (len(K),dim,len(lines)) == (20,1,6)
```
