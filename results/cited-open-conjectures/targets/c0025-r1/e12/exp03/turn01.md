```python
from collections import Counter
from fractions import Fraction as Q
from math import gcd, lcm
from random import Random
import shutil
import subprocess

degree, target = 8292375, Q(89, 325)

def gap_certificate():
    gap = shutil.which("gap")
    if not gap:
        return False
    script = r'''
if LoadPackage("ctbllib") = fail then QUIT; fi;
g := CharacterTable("Co1");;
name := First(Maxes(g), s -> Size(CharacterTable(s))*8292375 = Size(g));;
if name = fail then QUIT; fi;
h := CharacterTable(name);;
f := GetFusionMap(h,g);;
if f = fail then maps := PossibleClassFusions(h,g); else maps := [f]; fi;
if Length(maps) = 0 then QUIT; fi;
z := SizesCentralizers(g);; names := ClassNames(g);;
miss := Set(List(maps, m -> Difference([1..Length(z)],Set(m))));;
common := Intersection(miss);;
mass := Sum(common, i -> 1/z[i]);;
if Length(miss) = 1 or mass >= 89/325 then
  Print("CERT: H=",name,"; distinct missed sets=",Length(miss),"\n");
  Print("Certified missed columns and centralizers: ",
        List(common,i->[names[i],z[i]]),"\n");
  Print("Mass=",mass,"; mass minus target=",mass-89/325,"\n");
fi;
QUIT;
'''
    try:
        p = subprocess.run([gap, "-q", "-b"], input=script, text=True,
                           capture_output=True, timeout=55)
    except subprocess.TimeoutExpired:
        return False
    if p.returncode == 0 and "CERT:" in p.stdout:
        print(p.stdout.strip())
        return True
    return False

def lattice_certificate():
    # Independent fallback: delta = E_{h in H}[1 - 1/F(h)], where F(h)
    # counts fixed frames. This needs the M24 table, not a Co1 fusion.
    import numpy as np
    from sympy import Matrix
    from sympy.matrices.normalforms import hermite_normal_form
    from sympy.combinatorics import Permutation, PermutationGroup

    def span(ws):
        a = [0]
        for w in ws:
            a += [v ^ w for v in a]
        return a

    I = tuple(range(24))
    full = (1 << 24) - 1
    gen = []
    for j in range(12):
        w = 0xAE3 << j
        gen.append(w | ((w.bit_count() & 1) << 23))
    code = span(gen)
    C = set(code)
    assert Counter(w.bit_count() for w in code) == {
        0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
    octad = next(w for w in code if w.bit_count() == 8 and w < 1 << 23)

    # On the complement of an octad, the shortened code is RM(1,4).
    # Its affine translations give explicit Golay automorphisms.
    V, coords = {0, full ^ octad}, []
    for w in code:
        if not (w & octad) and w not in V:
            coords.append(w)
            V |= {w ^ v for v in V}
    assert len(coords) == 4
    labels = {i: sum(((w >> i) & 1) << j for j, w in enumerate(coords))
              for i in I if not (octad >> i) & 1}
    back = {v: i for i, v in labels.items()}
    perms = [tuple(range(1, 23)) + (0, 23)]
    for j in range(4):
        perms.append(tuple(back[labels[i] ^ (1 << j)] if i in labels else i
                           for i in I))
    def image(w, p):
        return sum(1 << p[i] for i in I if (w >> i) & 1)
    assert all(image(w, p) in C for w in gen for p in perms)
    M = 244823040
    assert PermutationGroup([Permutation(list(p)) for p in perms]).order() == M

    # ATLAS M24 rows: cycle shape, number of classes, centralizer order.
    # Each paired row consists of coprime powers. An odd power coprime
    # to |m| bijects the signed fibers over m and m^a, preserving F.
    rows = [
        ((1,)*24,1,M), ((1,)*8+(2,)*8,1,21504), ((2,)*12,1,7680),
        ((1,)*6+(3,)*6,1,1080), ((3,)*8,1,504),
        ((2,)*4+(4,)*4,1,384), ((1,)*4+(2,)*2+(4,)*4,1,128),
        ((4,)*6,1,96), ((1,)*4+(5,)*4,1,60),
        ((1,1,2,2,3,3,6,6),1,24), ((6,)*4,1,24),
        ((1,1,1,7,7,7),2,42), ((1,1,2,4,8,8),1,16),
        ((2,2,10,10),1,20), ((1,1,11,11),1,11),
        ((2,4,6,12),1,12), ((12,12),1,12), ((1,2,7,14),2,14),
        ((1,3,5,15),2,15), ((3,21),2,21), ((1,23),2,23)]
    assert sum(Q(k,z) for _,k,z in rows) == 1

    def cycles(p):
        seen, ans = set(), []
        for i in I:
            if i not in seen:
                c = []
                while i not in seen:
                    seen.add(i)
                    c.append(i)
                    i = p[i]
                ans.append(c)
        return ans
    def shape(cs):
        return tuple(sorted(map(len, cs)))
    reps = {}
    def record(p):
        cs = cycles(p)
        s = shape(cs)
        if s in reps:
            return
        reps[s] = p
        n = lcm(*s)
        for a in range(2, n + 1):
            if n % a == 0:
                q = list(I)
                for c in cs:
                    for j, i in enumerate(c):
                        q[i] = c[(j+a) % len(c)]
                reps.setdefault(shape(cycles(q)), tuple(q))
    rng = Random(2424)
    p = I
    record(p)
    for _ in range(100000):
        g = rng.choice(perms)
        p = tuple(g[i] for i in p)
        record(p)
        if len(reps) == len(rows):
            break
    assert set(reps) == {s for s,_,_ in rows}

    # Integral coordinates for sqrt(8)*Lambda: 4D24, twice the binary
    # generators, and (-3,1,...,1). B has lattice basis vectors as columns.
    e = np.eye(24, dtype=np.int32)
    bit = np.left_shift(np.int32(1), np.arange(24, dtype=np.int32))
    def binary(w):
        return ((w & bit) != 0).astype(np.int32)
    odd = np.ones(24, dtype=np.int32)
    odd[0] = -3
    generators = ([4*(e[i]-e[23]) for i in range(23)] + [8*e[23]]
                  + [2*binary(w) for w in gen] + [odd])
    B0 = hermite_normal_form(Matrix(np.stack(generators, axis=1).tolist()))
    assert abs(B0.det()) == 8**12
    K0 = 8*B0.inv()
    assert all(x.is_Integer for x in K0)
    B = np.array(B0.tolist(), dtype=np.int32)
    K = np.array(K0.tolist(), dtype=np.int32)
    gram = B.T @ B
    assert not (gram % 8).any()
    gram //= 8

    # Frames are the nonzero singular residues other than the norm-4
    # residues. Remove the latter using all three minimal-vector shapes.
    parity = np.array([i.bit_count() & 1 for i in range(65536)], dtype=np.uint8)
    qval = np.zeros(1 << 24, dtype=np.uint8)
    for i in I:
        n = 1 << i
        mask = sum((int(gram[i,j]) & 1) << j for j in range(i))
        x = np.arange(n, dtype=np.uint32) & mask
        qval[n:2*n] = (qval[:n] ^ parity[x & 65535] ^ parity[x >> 16]
                       ^ int((gram[i,i]//2) & 1))
    frame = qval == 0
    del qval
    frame[0] = False
    def remove(X):
        a = X @ K.T
        assert not (a % 8).any()
        frame[((a//8) & 1) @ bit] = False
    for i in I:
        for j in range(i):
            remove(np.stack([4*(e[i]+e[j]), 4*(e[i]-e[j])]))
    S = np.array([[1-2*((a >> j) & 1) for j in range(8)]
                  for a in range(256) if a.bit_count() % 2 == 0], dtype=np.int32)
    X = np.zeros((len(S),24), dtype=np.int32)
    for w in code:
        if w.bit_count() == 8:
            X.fill(0)
            X[:, binary(w).astype(bool)] = 2*S
            remove(X)
    signs = np.stack([1-2*binary(w) for w in code])
    for i in I:
        X = signs.copy()
        X[:,i] *= -3
        remove(X)
    assert int(frame.sum()) == degree

    def eliminate(cols):
        piv, ker = {}, []
        for i, v in enumerate(cols):
            u = 1 << i
            while v:
                j = v.bit_length()-1
                if j not in piv:
                    piv[j] = v, u
                    break
                a, b = piv[j]
                v, u = v ^ a, u ^ b
            if not v:
                ker.append(u)
        return piv, ker

    delta = Q(0)
    for s, k, z in rows:
        p = reps[s]
        if p == I:
            # M24 is transitive on octads and on dodecads; -I is trivial.
            fibers = {0:2, octad:1518, next(w for w in code if w.bit_count()==12):2576}
        else:
            piv, _ = eliminate([full] + [w ^ image(w,p) for w in gen])
            basis = sorted(piv.items(), reverse=True)
            fibers = Counter()
            for w in code:
                for j, (v, _) in basis:
                    if (w >> j) & 1:
                        w ^= v
                fibers[w] += 1
        PB = B[np.argsort(p), :]
        hist = Counter()
        for w, count in fibers.items():
            if w == 0 and p == I:
                f = degree
            else:
                A = K @ ((1-2*binary(w))[:,None] * PB)
                assert not (A % 8).any()
                packed = bit @ ((A//8) & 1)
                _, ker = eliminate([int(v) ^ (1 << i) for i,v in enumerate(packed)])
                U = np.empty(1 << len(ker), dtype=np.int32)
                U[0] = 0
                for j, v in enumerate(ker):
                    n = 1 << j
                    U[n:2*n] = U[:n] ^ v
                f = int(frame[U].sum())
            assert f >= 1
            hist[f] += count
        assert sum(hist.values()) == 4096
        delta += Q(k,z) * sum(Q(t*(f-1),4096*f) for f,t in hist.items())
        d = gcd(*hist.values())
        print("cycles", dict(sorted(Counter(s).items())), "M24 mass", Q(k,z),
              "fixed frames : relative frequency", sorted((f,t//d) for f,t in hist.items()))
    order = degree * 2048 * M
    assert (order * delta).denominator == 1
    print("CERT: degree", degree, "|Co1|", order, "derangements", order*delta)
    print("delta =", delta, "; delta - 89/325 =", delta-target)

if not gap_certificate():
    lattice_certificate()
```
