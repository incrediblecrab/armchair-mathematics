```python
from itertools import product, combinations_with_replacement
from collections import Counter
from math import comb

# Edge 3*i+s is L_i R_{i+s}. Reflection interchanges L_i and R_{-i}.
I = range(5)
edges = range(15)
G = [tuple(3*((h + (-i-s if flip else i)) % 5)+s
           for i in I for s in range(3)) for flip in range(2) for h in I]

def act(mask, g):
    return sum(1 << g[e] for e in edges if mask >> e & 1)

lanes = [sum(1 << (3*i+s) for i in I) for s in range(3)]
def quotient(p):
    return ((p & lanes[1]).bit_count() % 2
            + 2*((p & lanes[2]).bit_count() % 2))

cycle = {p for p in range(1 << 15)
         if all(((p >> (3*i)) & 7).bit_count() % 2 == 0 for i in I)
         and all(sum((p >> (3*((j-s) % 5)+s)) & 1 for s in range(3)) % 2 == 0
                 for j in I)}
constant = {p for p in cycle if act(p, G[1]) == p}
assert (len(cycle), len(constant)) == (64, 4)
quotients = [(0,), (0,1), (0,2), (0,3), (0,1,2,3)]
codes = {(large, Q): frozenset(p for p in (cycle if large else constant)
                                 if quotient(p) in Q)
         for large in (False, True) for Q in quotients}

# Independently enumerate every invariant subspace by adjoining group orbits.
def extend(W, orbit):
    w = set(W)
    for x in orbit:
        if x not in w:
            w |= {v ^ x for v in w}
    return frozenset(w)

orbits = {frozenset(act(p,g) for g in G) for p in cycle}
zero = frozenset({0})
seen, todo = {zero}, [zero]
while todo:
    w = todo.pop()
    for orb in orbits:
        v = extend(w, orb)
        if v not in seen:
            seen.add(v)
            todo.append(v)
assert seen == set(codes.values())

match = sorted(sum(1 << (3*i+ss[i]) for i in I)
               for ss in product(range(3), repeat=5)
               if len({(i+ss[i]) % 5 for i in I}) == 5)
faces = {0}
for v in match:
    faces |= {f | v for f in faces}
faces.remove(0)

def dimension(f):
    comp = list(range(10))
    for e in edges:
        if f >> e & 1:
            i, s = divmod(e, 3)
            a, b = comp[i], comp[5+(i+s) % 5]
            comp = [a if x == b else x for x in comp]
    return f.bit_count()-10+len(set(comp))

# A margin-2 array is a sum of two matchings. (support, parity) determines it.
points = sorted({(u | v, u ^ v) for u,v in combinations_with_replacement(match, 2)})
reps, face_orbits = [], Counter()
for f in sorted(faces):
    d = dimension(f)
    images = [act(f,g) for g in G]
    if d < 2 or f != min(images):
        continue
    stab = [g for g,v in zip(G,images) if v == f]
    witnesses = [(a,p) for a,p in points if a & ~f == 0
                 and all(act(a,g) == a and act(p,g) == p for g in stab)]
    reps.append((d,f,witnesses))
    face_orbits[d] += 1
reps.sort()
print("matchings, margin-2 arrays, required face orbits by dimension:",
      len(match), len(points), sorted(face_orbits.items()))
bad = {}
for key,W in codes.items():
    bad[key] = [(d,f) for d,f,pts in reps if not any(p in W for a,p in pts)]
    print("code", key, "|W|", len(W), "failed face orbits", len(bad[key]))
seedbad = set(bad[False,(0,)])
for d,f,pts in reps:
    if d == 2 and (d,f) in seedbad:
        print("seed failed square/2-face: support, vertices, possible fixed (support,parity):",
              f, [v for v in match if v & ~f == 0], pts)
        break

# For doubled margin n=2m, set c_i=A_{i,2}. Column conservation gives
# A_{i,1}=k-c_i-c_{i-1}, A_{i,0}=n-k+c_{i-1}, with k uniquely determined.
# The quotient bits are k mod 2 and sum(c_i) mod 2.
def count(m, cls):
    n = 2*m
    rg = range(n+1)
    if cls == 'E':
        it = product(rg, repeat=5)
    elif cls == 'R':
        it = ((u,)*5 for u in rg)
    else:
        it = ((u,v,v,u,w) for u,v,w in product(rg,repeat=3))
    hist = Counter()
    for u,v,w,x,y in it:
        lo = max(u+v,v+w,w+x,x+y,y+u)
        hi = n+min(u,v,w,x,y)
        if lo > hi:
            continue
        const = not (((u^v)|(u^w)|(u^x)|(u^y)) & 1)
        highbit = 2*((u+v+w+x+y) & 1)
        even = hi//2-(lo-1)//2
        hist[const,highbit] += even
        hist[const,highbit+1] += hi-lo+1-even
    return {key: sum(v for (c,q),v in hist.items() if (large or c) and q in Q)
            for key in codes for large,Q in [key]}

counts = {cls: [count(m,cls) for m in range(10 if cls == 'S' else 7)]
          for cls in 'ERS'}
for key,W in codes.items():
    assert counts['E'][1][key] == sum(p in W for a,p in points)

def coeff(a,b,i):
    return sum(x*b[i-j] for j,x in enumerate(a) if 0 <= i-j < len(b))

DE = [(-1)**j*comb(7,j) for j in range(8)]
DR = [1,-2,1,0,0,-1,2,-1]  # (1-t)^2(1-t^5)
DS = [coeff([(-1)**j*comb(5,j) for j in range(6)], [1,2,1], i)
      for i in range(8)]     # (1-t)^5(1+t)^2
for key,W in codes.items():
    E,R,S = [[a[key] for a in counts[c]] for c in 'ERS']
    trace = [(coeff(DE,E,i),coeff(DR,R,i),coeff(DS,S,i)) for i in range(7)]
    mult = []
    for e,r,s in trace:
        a,b,c = e+4*r+5*s, e+4*r-5*s, e-r
        assert a%10 == b%10 == c%5 == 0
        mult.append((a//10,b//10,c//5))  # third entry applies to each 2D irrep
    print("code", key, "N1,N2", list(zip(E,R,S))[1:3], "sign(phi2)", mult[2][1])
    if bad[key]:
        continue
    # S is a degree-4 quasipolynomial of period dividing 2. Thus
    # (1-t^2)^5 sum S_m t^m has degree <=9 and these ten counts determine it.
    # Check that it equals (1+t)^3 times the reflected numerator through degree 6.
    h = [sum((-1)**j*comb(5,j)*S[i-2*j] for j in range(i//2+1)) for i in range(10)]
    polynomial = h == [coeff([1,3,3,1],[s for e,r,s in trace],i) for i in range(10)]
    print("  E,R,S through degree 6:", list(zip(E,R,S)))
    print("  polynomial:", polynomial, "multiplicities (triv,sign,each 2D):", mult)
    if not polynomial or any(min(v) < 0 for v in mult):
        print("  W:", sorted(W), "reflected rational numerator over (1+t)^3:", h)
        print("  support witnesses (face, array support, array parity):",
              [(f,*next((a,p) for a,p in pts if p in W)) for d,f,pts in reps])
```
