```python
from collections import Counter
from fractions import Fraction
from math import comb, lcm
import random
import numpy as np

# F4 on its 26-dimensional short-root ideal in characteristic two.
A = ((2,-1,0,0), (-1,2,-1,0), (0,-2,2,-1), (0,0,-1,2))
simple = [tuple(int(i == j) for j in range(4)) for i in range(4)]
def pair(i, a):
    return sum(x*y for x,y in zip(A[i], a))
def roots(a):
    seen, todo = {a}, [a]
    for b in todo:
        for i in range(4):
            c = list(b)
            c[i] -= pair(i, b)
            c = tuple(c)
            if c not in seen:
                seen.add(c)
                todo.append(c)
    return seen

short, long = roots(simple[3]), roots(simple[0])
R = short | long
S = sorted(short)
idx = {a:i for i,a in enumerate(S)}
assert len(short) == len(long) == 24

def add(a, b, k):
    return tuple(x+k*y for x,y in zip(a,b))
def X(a):
    cols = []
    for i,b in enumerate(S):
        z = 1 << i
        if b == tuple(-u for u in a):
            z ^= 1 << idx[a]
            for j in (2,3):
                z ^= (a[j] % 2) << (22+j)
        elif b != a:
            p = 0
            while add(b,a,-p-1) in R:
                p += 1
            k = 1
            while (c := add(b,a,k)) in R:
                if comb(p+k,k) % 2:
                    z ^= 1 << idx[c]
                k += 1
        cols.append(z)
    for j in (2,3):
        z = 1 << (22+j)
        if pair(j,a) % 2:
            z ^= 1 << idx[a]
        cols.append(z)
    return cols
def act(M, z):
    out = 0
    while z:
        b = z & -z
        out ^= M[b.bit_length()-1]
        z -= b
    return out
def mul(M, N):
    return [act(M,z) for z in N]

x = [X(a) for a in simple]
n = [mul(xi, mul(X(tuple(-u for u in a)), xi)) for xi,a in zip(x,simple)]
n23 = mul(n[1], n[2])
# Relative simple root groups and Weyl generators of the Ree fixed group.
M = [mul(x[0],x[3]), mul(x[1],mul(x[2],X(add(simple[1],simple[2],1)))),
     mul(n[0],n[3]), mul(n23,n23)]
highest = max(S, key=sum)
v = 1 << idx[highest]
orb, pos = [v], {v:0}
for v in orb:
    for m in M:
        w = act(m,v)
        if w not in pos:
            pos[w] = len(orb)
            orb.append(w)
    assert len(orb) <= 1755
d = len(orb)
assert d == 1755
E = np.arange(d, dtype=np.uint16)
P = [np.array([pos[act(m,v)] for v in orb], dtype=E.dtype) for m in M]
def inv(p):
    u = np.empty_like(p)
    u[p] = E
    return u

# Work only with commutators and their conjugates, hence inside the Tits group.
rng = random.Random(21755)
comms = [a[b[inv(a)[inv(b)]]] for i,a in enumerate(P) for b in P[:i]]
gens = [c for c in comms if not np.array_equal(c,E)]
for _ in range(12):
    a = E
    for _ in range(8):
        a = rng.choice(P)[a]
    gens.append(a[rng.choice(comms)[inv(a)]])

T = [None]*d
T[0] = E
todo = [0]
for i in todo:
    for g in gens:
        j = int(g[i])
        if T[j] is None:
            T[j] = g[T[i]]
            todo.append(j)
assert len(todo) == d
Ti = [inv(t) for t in T]
Gorder = 17971200
Horder = Gorder // d
hg, keys, H = [], {E.tobytes()}, [E]
for _ in range(1000):
    i, g = rng.randrange(d), rng.choice(gens)
    h = Ti[int(g[i])][g[T[i]]]
    assert h[0] == 0
    if h.tobytes() in keys:
        continue
    hg.append(h)
    H, keys = [E], {E.tobytes()}
    for a in H:
        for b in hg:
            c = b[a]
            k = c.tobytes()
            if k not in keys:
                keys.add(k)
                H.append(c)
                assert len(H) <= Horder
    if len(H) == Horder:
        break
assert len(H)*d == Gorder
del keys
hist = Counter(int(np.count_nonzero(h == E)) for h in H)
nonD = d * sum(Fraction(m,f) for f,m in hist.items())
assert nonD.denominator == 1
D = Gorder - int(nonD)
print("degree, |H|, |G|:", d,len(H),Gorder)
print("H histogram (fixed points, multiplicity):", sorted(hist.items()))
print("D, delta, 325D-89|G|:", D,Fraction(D,Gorder),325*D-89*Gorder, flush=True)

# Find zero classes and certify their sizes and inequivalence. Every conjugator
# has the unique form T[i]*h. Equality of group elements need only be tested
# on a base, found here using the exhaustively enumerated stabilizer.
B = np.stack(H).T.copy()
del H
base = [0]
surv = np.arange(Horder)
for b in rng.sample(range(1,d), d-1):
    reduced = surv[B[b,surv] == b]
    if len(reduced) < len(surv):
        base.append(b)
        surv = reduced
    if len(surv) == 1:
        break
assert len(surv) == 1
def conjugators(p, q, first=False):
    col = B[int(p[0])]
    sort = np.argsort(col)
    cuts = np.r_[0,np.cumsum(np.bincount(col,minlength=d))]
    total = 0
    for i,t in enumerate(T):
        u = int(Ti[i][q[i]])
        cand = sort[cuts[u]:cuts[u+1]]
        for b in base[1:]:
            if not len(cand):
                break
            cand = cand[q[t[B[b,cand]]] == t[B[int(p[b]),cand]]]
        total += len(cand)
        if first and total:
            return total
    return total
def order(p):
    seen, o = bytearray(d), 1
    for i in range(d):
        if not seen[i]:
            j, k = i, 0
            while not seen[j]:
                seen[j] = 1
                j, k = int(p[j]), k+1
            o = lcm(o,k)
    return o

reps, rows, counted = {}, [], 0
for _ in range(5000):
    p = T[rng.randrange(d)][B[:,rng.randrange(Horder)]]
    if np.any(p == E):
        continue
    o = order(p)
    if any(conjugators(p,q,True) for q in reps.get(o,[])):
        continue
    c = conjugators(p,p)
    assert c and Gorder % c == 0
    reps.setdefault(o,[]).append(p)
    rows.append((o,c,Gorder//c))
    counted += Gorder//c
    assert counted <= D
    if counted == D:
        break
assert counted == D
print("all zero classes (element order, centralizer order, class size):", sorted(rows))
print("orders absent from H by Lagrange:", sorted(o for o in reps if Horder % o))
```
