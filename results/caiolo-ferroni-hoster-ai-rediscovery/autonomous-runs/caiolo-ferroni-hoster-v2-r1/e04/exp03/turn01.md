```python
from math import comb, factorial
from fractions import Fraction
from itertools import combinations_with_replacement
from collections import Counter, defaultdict
import numpy as np
import sympy as sp

t = sp.Symbol("t")
lines = {sum(1 << (int(i)-1) for i in s)
         for s in ("123","456","157","247","168","348","269","359")}
special = 0b111 << 6

def zeta(A):
    # For each fixed upper flat, count its labeled subsets of each lower type.
    Z = A.copy()
    for axis, n in enumerate(Z.shape):
        W = np.moveaxis(Z, axis, 0)
        for i in range(n-1, 0, -1):
            W[i] += W[0]
            for j in range(1, i):
                W[i] += comb(i,j)*W[j]
    return Z

def polynomial(rank, caps):
    r = sum(caps)-3
    h = r-1
    flat = np.ones(rank.shape, dtype=bool)
    for i in range(9):
        R = np.moveaxis(rank, i, 0)
        np.moveaxis(flat, i, 0)[:-1] &= R[1:] > R[:-1]

    # Pack the polynomial by evaluation at B. By Thm 4.9 and the EL-labeling,
    # H*(1) <= 2^h times the number of maximal chains, at most 2^h n!.
    B = 1 << ((factorial(sum(caps)) << h).bit_length())
    weights = [(-1)**(d+1)*((B**(d+1)-1)//(B-1)) for d in range(r+1)]
    Z = []
    top = tuple(caps)
    for k in range(r+1):
        sel = flat & (rank == k)
        F = np.zeros(rank.shape, dtype=object)
        if k == 0:
            assert sel.sum() == 1 and sel[(0,)*9]
            F[sel] = 1
        else:
            F[sel] = sum(weights[k-j]*Z[j][sel] for j in range(k))
        if k < r:
            Z.append(zeta(F))
        else:
            assert sel.sum() == 1 and sel[top]
            # Both versions of Prop 4.7 at the labeled top.
            packed = int(F[top] + sum((-B)**(r-j)*Z[j][top] for j in range(r)))
            assert B*packed == F[top] + sum((-1)**(r-j)*Z[j][top] for j in range(r))
    H = []
    for _ in range(h+1):
        packed, v = divmod(packed, B)
        H.append(v)
    assert packed == 0 and H == H[::-1] and sum(H) < B
    G = []
    for j in range(h//2+1):
        G.append(H[j] - sum(g*comb(h-2*i,j-i) for i,g in enumerate(G)))
    assert G[0] > 0 and min(G) >= 0
    return tuple(G), int(flat.sum())

def variations(signs):
    s = [v for v in signs if v]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    Q = P.sqf_part()
    chain = Q.sturm()
    left = variations([sp.sign(f.LC())*(-1)**f.degree() for f in chain])
    right = variations([sp.sign(f.eval(0)) for f in chain])
    return int(P.degree()), int(Q.degree()), int(left-right)

def sign_at_minus(g, a):
    p,q = -a.numerator,a.denominator
    v = sum(c*p**j*q**(len(g)-1-j) for j,c in enumerate(g))
    return (v > 0) - (v < 0)

results = defaultdict(list)
samples = {(1,1,1),(1,1,10),(4,4,4)}
base = np.array([min(3,i.bit_count())-(i in lines) for i in range(512)])
for s in range(3,13):
    paired = Counter()
    for abc in combinations_with_replacement(range(1,s-1),3):
        if sum(abc) != s:
            continue
        caps = (1,)*6 + abc
        shape = tuple(v+1 for v in caps)
        coords = np.indices(shape, dtype=np.int16)
        mask = sum((coords[i] < n).astype(np.int16) << i for i,n in enumerate(caps))
        no789 = coords.sum(axis=0)-3+base[mask]
        diff = mask == special
        assert int(diff.sum()) == abc[0]*abc[1]*abc[2]
        pair = []
        for label,rank in (("without789",no789),("with789",no789-diff)):
            g, nf = polynomial(rank,caps)
            cert = sturm(g)
            pair.append((g,cert))
            results[s+3].append(g)
            if abc in samples or cert[1] != cert[2]:
                print(abc,label,"flat types",nf,"gamma ascending",g,
                      "(degree,sqf degree,negative roots)",cert,flush=True)
        assert pair[0][0][0]-pair[1][0][0] == abc[0]*abc[1]*abc[2]
        paired[pair[0][1],pair[1][1]] += 1
    # Look for one exact list of sign separators valid for both line choices
    # and every tested length triple of this rank.
    gs = results[s+3]
    d = len(gs[0])-1
    cuts = []
    for a in sorted({Fraction(2)**e*m for e in range(-24,17)
                     for m in (1,Fraction(3,2))}):
        if len(cuts) == d-1:
            break
        if all(sign_at_minus(g,a) == (-1)**(len(cuts)+1) for g in gs):
            cuts.append(a)
    print("rank",s+3,"paired Sturm histogram",dict(paired),
          "common interior separators, from zero:",
          [str(-a) for a in cuts] if len(cuts)==d-1 else "not found",flush=True)
print("TOTAL",sum(map(len,results.values())),"polynomials",flush=True)
```
