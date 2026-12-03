```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
import numpy as np
from sympy import Matrix

I = np.eye(6, dtype=np.int16)
A = 2*I
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    A[i,j] = A[j,i] = -1
gamma = I[[4,3,2,1,0,5]]
B = I[:,[0,1,2,5]].copy()
B[4,0] = B[3,1] = 1

def reflection(r):
    return I - np.outer(r, r @ A)

gens = [reflection(r) for r in I]

def closure(gs):
    seen = {I.tobytes(): I}
    todo = [I]
    while todo:
        w = todo.pop()
        for v in gs:
            m = v @ w
            k = m.tobytes()
            if k not in seen:
                seen[k] = m
                todo.append(m)
    return list(seen.values())

folded = closure([gens[0]@gens[4], gens[1]@gens[3], gens[2], gens[5]])
assert len(folded) == 1152
roots = set(map(tuple,I.tolist()))
todo = list(roots)
while todo:
    x = todo.pop()
    for v in gens:
        y = tuple(map(int,v @ x))
        if y not in roots:
            roots.add(y)
            todo.append(y)
positive = sorted(r for r in roots if sum(r)>0)
z = np.array(next(x for x in product(range(3),repeat=6)
                  if any(x) and not any((A@x)%3)), dtype=np.int16)

def central_shifts(d,x):
    m = 3*d
    x0 = tuple(map(int,(3*x)%m))
    seen,todo = {x0}, [x0]
    while todo:
        t = todo.pop()
        for v in gens:
            u = tuple(map(int,(v@t)%m))
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return sum(tuple(map(int,(3*x+j*d*z)%m)) in seen for j in range(3))

def det2(w):
    return abs(int(Matrix((2*w-np.eye(len(w),dtype=np.int16)).tolist()).det()))

# Enumerate GL4(2) on the natural module, and record which unipotent
# classes meet the subgroup preserving the alternating antidiagonal form.
def binary_A3():
    V = np.array(list(product(range(2),repeat=4)),dtype=np.int16)
    E = np.eye(4,dtype=np.int16)
    J = E[::-1]
    gc,hc = Counter(), Counter()
    for n in range(0,65536,1024):
        bits = np.arange(n,n+1024)[:,None] >> np.arange(16) & 1
        g = bits.astype(np.int16).reshape(-1,4,4)
        g = g[~np.any(np.all((g@V[1:].T)%2==0,axis=1),axis=1)]
        h = np.all((g.transpose(0,2,1)@J@g)%2==J,axis=(1,2))
        N = (g-E)%2
        p = N.copy()
        kernels = []
        for _ in range(4):
            kernels.append(np.sum(np.all((p@V.T)%2==0,axis=1),axis=1))
            p = (p@N)%2
        for row,hit in zip(zip(*kernels),h):
            if row[-1]==16:
                typ = tuple(map(int,row))
                gc[typ] += 1
                hc[typ] += int(hit)
    assert sum(gc.values())==4096 and sum(hc.values())==256
    return gc,hc

a3g,a3h = binary_A3()
print("GL4(2) unipotent classes: kernel sizes of (u-I)^j, class size, Sp4(2) intersection")
for k,n in sorted(a3g.items()):
    print(k,n,a3h[k])

labels = [
 (3,(1,2,3,2,1,2),27590492160), (3,(2,3,4,3,2,2),1567641600),
 (3,(2,4,6,4,2,3),10077696), (5,(3,5,7,5,3,4),100800),
 (7,(3,6,9,6,3,5),141120), (7,(5,9,12,9,5,6),1176),
 (9,(5,9,13,9,5,7),324), (9,(6,11,15,11,6,8),162),
 (15,(7,14,20,14,7,11),900), (15,(9,17,25,18,10,13),90)]
extra = []
for d,coords,expected in labels:
    x = np.array(coords,dtype=np.int16)
    pos = [r for r in positive if (r @ (A@x))%d==0]
    decomposable = {tuple(a+b for a,b in zip(u,v)) for u in pos for v in pos}
    simple = [r for r in pos if r not in decomposable]
    R = np.array(pos,dtype=np.int16).T
    w = next(v for v in folded if not np.any((2*v@x-x)%d)
             and np.all(np.sum(v@R,axis=0)>0))
    f = w @ gamma
    wc = closure([reflection(np.array(r,dtype=np.int16)) for r in simple])
    hpos = np.array([r for r in pos if r <= tuple(gamma@r)],dtype=np.int16).T
    pg = ph = 0
    for v in wc:
        if np.array_equal(v@f,f@v):
            pg += 2**int(np.count_nonzero(np.sum(v@R,axis=0)<0))
            if np.array_equal(v@gamma,gamma@v):
                ph += 2**int(np.count_nonzero(np.sum(v@hpos,axis=0)<0))
    shifts = central_shifts(d,x)
    # The Bruhat sum counts flags. Multiply by the full Borel order:
    # turn 3 omitted its unipotent factor, |U| = q^(number of positive roots).
    cg = Fraction(2**len(pos)*det2(f)*pg*shifts,3)
    ch = 2**hpos.shape[1]*det2((w@B)[[0,1,2,5],:])*ph
    def nodes(mat):
        return tuple(simple.index(tuple(mat@r)) for r in simple)
    F, graph = nodes(f), nodes(gamma)
    n = len(simple)
    edges = [(i,j) for i,r in enumerate(simple) for j,t in enumerate(simple[:i])
             if np.array(r)@A@t != 0]
    print(f"|s|={d} C_G={cg} (expected {expected}) C_H={ch} component={shifts}"
          f" nodes={n} edges={edges} F={F} graph={graph}",flush=True)
    assert cg == expected and int(cg)%ch==0
    cg = int(cg)
    if shifts==1 and not edges:
        # Each Frobenius orbit of k nodes gives SL2(2^k), with one
        # nonidentity unipotent class of size 2^(2k)-1. The folded subgroup
        # meets precisely the supports invariant under the graph permutation.
        orbits = []
        unused = set(range(n))
        while unused:
            i = min(unused)
            orbit = []
            while i in unused:
                unused.remove(i)
                orbit.append(i)
                i = F[i]
            orbits.append(tuple(orbit))
        for mask in product(range(2),repeat=len(orbits)):
            support = {i for b,orb in zip(mask,orbits) if b for i in orb}
            if support != {graph[i] for i in support}:
                size = prod(4**len(orb)-1 for b,orb in zip(mask,orbits) if b)
                assert cg%size==0
                extra.append((2*d,cg//size,(d,coords),"A1 support",sorted(support)))
    elif (shifts==1 and n==3 and len(edges)==2 and len(pos)==6
          and F==tuple(range(n)) and graph!=F):
        # Split A3, folded to C2. In characteristic 2 the split A3
        # finite derived group here is GL4(2), with no diagonal outers.
        for typ,size in a3g.items():
            if not a3h[typ]:
                order = next(2**i for i in range(3) if typ[2**i-1]==16)
                assert cg%size==0
                extra.append((d*order,cg//size,(d,coords),"A3 kernels",typ))

print("New missing mixed classes (order, centralizer, semisimple label, unipotent label):")
for row in extra:
    print(row)
# An order-11 semisimple element has C_G=66 with A1(2) as derived
# subgroup. Its three nonidentity unipotents give a single class above it.
old = [(11,66),(22,22),(33,33),(19,19),(35,35)]*2
oldmass = sum(Fraction(1,c) for _,c in old)
assert oldmass == Fraction(2518,7315)
added = sum(Fraction(1,row[1]) for row in extra)
print("Semisimple-missing subtotal =",oldmass,"new mixed mass =",added,
      "certified subtotal =",oldmass+added,"gap =",oldmass+added-Fraction(89,325))
```
