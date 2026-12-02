```python
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path
import os, shutil
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

# Check for offline catalogue data without searching outside the working directory.
hits = []
for root, dirs, files in os.walk(".", followlinks=False):
    dirs[:] = [d for d in dirs if not d.startswith(".") and not Path(root, d).is_symlink()]
    if len(Path(root).parts) >= 5:
        dirs.clear()
    for name in dirs + files:
        s = name.lower()
        if any(t in s for t in ("hanaki", "miyamoto", "atlas", "scheme", "aslib", "association")) or (
            s.startswith(("as", "sc")) and s[2:3].isdigit()
        ) or s.endswith((".gap", ".g", ".gi", ".gap.gz")):
            hits.append(str(Path(root, name)))
print("Offline catalogue hints:", sorted(hits)[:80], "total", len(hits))
print("GAP available:", bool(shutil.which("gap")), "Sage available:", bool(shutil.which("sage")))

counts = defaultdict(Counter)
ranks = defaultdict(Counter)
sources = defaultdict(list)

def scan(X, moves, ident, group_order):
    n = len(X)
    # A point stabilizer has order |G|/n, so rank >= n^2/|G|.
    if n < 6 or n > isqrt(12 * group_order):
        return
    X = sorted(X)
    index = {x:i for i,x in enumerate(X)}
    gens = [np.fromiter((index[f(x)] for x in X), np.int32, count=n) for f in moves]
    # The SCCs of the diagonal permutation action are exactly its orbitals.
    m = len(gens)
    dest = np.stack([(p[:,None] * n + p).ravel() for p in gens], axis=1).ravel()
    ptr = np.arange(0, n*n*m + 1, m, dtype=np.int32)
    adj = csr_matrix((np.ones(len(dest), np.int8), dest, ptr), shape=(n*n, n*n))
    r, lab = connected_components(adj, directed=True, connection="strong")
    group = ident[0]
    ranks[group][r] += 1
    if not 6 <= r <= 12:
        return
    lab = lab.reshape(n,n)
    # Relation 0 is diagonal. Other IDs follow first occurrence in the base row.
    keys = list(dict.fromkeys(lab[0].tolist()))
    assert len(keys) == r
    relabel = np.empty(r, dtype=np.int32)
    relabel[keys] = np.arange(r)
    lab = relabel[lab]
    row = lab[0]
    reps = [int(np.flatnonzero(row == h)[0]) for h in range(r)]
    tr = [int(lab[y,0]) for y in reps]
    assert all(tr[tr[h]] == h for h in range(r))
    atoms = [tuple(sorted({h,tr[h]})) for h in range(1,r) if h <= tr[h]]
    # P[j,h,l]: number of j-neighbors in base suborbit l from a vertex in h.
    P = np.empty((r,r,r), dtype=np.int32)
    for h,y in enumerate(reps):
        P[:,h,:] = np.bincount(r*lab[y]+row, minlength=r*r).reshape(r,r)
    C = counts[group]
    C["schemes"] += 1
    for t in range(1, min(len(atoms),r-5)+1):
        for chosen in combinations(atoms,t):
            I = tuple(sorted(j for atom in chosen for j in atom))
            if len(I) > r-5:
                continue
            C["unions"] += 1
            T = P[list(I)].sum(axis=0)
            L = np.full(r,-1,dtype=int)
            L[0] = 0
            front = L == 0
            d = 0
            while True:
                front = T[front].any(axis=0) & (L == -1)
                if not front.any():
                    break
                d += 1
                L[front] = d
            if (L < 0).any():
                C["disconnected"] += 1
                continue
            if d < 5:
                C["short"] += 1
                continue
            M = np.stack([T[:,L==j].sum(axis=1) for j in range(d+1)],axis=1)
            B = [M[L==j][0] for j in range(d+1)]
            if any(not (M[L==j] == B[j]).all() for j in range(d+1)):
                C["not_DR"] += 1
                continue
            b = tuple(int(B[j][j+1]) for j in range(d))
            c = tuple(int(B[j][j-1]) for j in range(1,d+1))
            C["DR"] += 1
            sources[b,c].append((ident,n,r,X[0],tuple(X[reps[j]] for j in I)))

def split_orbits(universe, moves, ident, group_order):
    remaining = set(universe)
    while remaining:
        x = min(remaining)
        remaining.remove(x)
        orbit = [x]
        for y in orbit:
            for f in moves:
                z = f(y)
                if z in remaining:
                    remaining.remove(z)
                    orbit.append(z)
        scan(orbit, moves, ident, group_order)

def perm(n, cycles):
    p = list(range(n))
    for cycle in cycles:
        for i,j in zip(cycle, cycle[1:]+cycle[:1]):
            p[i-1] = j-1
    return tuple(p)

def experiment(n, order):
    name = "M"+str(n)
    gens = [perm(n,[list(range(1,12))]), perm(n,[[3,7,11,8],[4,10,5,6]])]
    if n == 12:
        gens.append(perm(n,[[1,12],[2,11],[3,6],[4,8],[5,9],[7,10]]))
    G = PermutationGroup([Permutation(list(p)) for p in gens])
    assert G.order() == order, (name,G.order())
    full = (1<<n)-1
    masks = [[s for s in range(full+1) if s.bit_count()==k] for k in range(n+1)]
    tables = []
    for p in gens:
        tab = [0]*(full+1)
        for s in range(1,full+1):
            bit = s & -s
            tab[s] = tab[s-bit] | (1<<p[bit.bit_length()-1])
        tables.append(tab)

    # Cosets of stabilizers of ordered or unordered partitions into 2 or 3 blocks.
    sizes = [(a,n-a) for a in range(1,n//2+1)]
    sizes += [(a,b,n-a-b) for a in range(1,n//3+1)
              for b in range(a,(n-a)//2+1)]
    for sz in sizes:
        if len(sz)==2:
            raw = [(a,full^a) for a in masks[sz[0]]]
        else:
            raw = [(a,b,full^a^b) for a in masks[sz[0]] for b in masks[sz[1]] if not a&b]
        for unordered in ([False,True] if len(set(sz)) < len(sz) else [False]):
            # Sizes may differ: sorting masks is still a valid canonical form
            # for unordered partitions, because permutations preserve block sizes.
            canon = (lambda x: tuple(sorted(x))) if unordered else tuple
            moves = [lambda x,tab=tab,canon=canon: canon(tab[s] for s in x) for tab in tables]
            split_orbits((canon(x) for x in raw), moves, (name,"partition",sz,unordered), order)

    # Additional coset actions G/C_G(g), including non-involutory classes.
    conj = []
    for p in gens:
        inv = tuple(p.index(i) for i in range(n))
        conj.append(lambda x,p=p,inv=inv: tuple(p[x[j]] for j in inv))
    split_orbits((tuple(p) for p in G.generate_schreier_sims(af=True)),
                 conj,(name,"conjugacy"),order)
    print(name, "rank histogram after degree bound:", sorted(ranks[name].items()))
    print(name, "rank 6..12 screen:", dict(counts[name]), flush=True)

experiment(11,7920)
experiment(12,95040)

def certificate(b,c):
    x = sp.Symbol("x")
    d,k = len(b),b[0]
    b,c = b+(0,), (0,)+c
    a = [k-b[i]-c[i] for i in range(d+1)]
    one = sp.Poly(1,x,domain=sp.QQ)
    lin = lambda v: sp.Poly(x-v,x,domain=sp.QQ)
    q0,q1 = one,lin(a[0])
    u = [one,lin(a[0]).mul_ground(sp.Rational(1,k))]
    for j in range(1,d+1):
        q0,q1 = q1,lin(a[j])*q1 - b[j-1]*c[j]*q0
        if j<d:
            u.append((lin(a[j])*u[-1]-c[j]*u[-2]).mul_ground(sp.Rational(1,b[j])))
    chi = q1
    intervals = chi.intervals(eps=sp.Rational(1,10**15))
    assert len(intervals)==d+1 and all(m==1 for _,m in intervals)
    box = intervals[-2][0]
    def sign(F):
        l,h = box
        if l==h:
            return int(sp.sign(F.eval(l)))
        if F.is_zero or (F.gcd(chi).degree()>0 and F.gcd(chi).count_roots(l,h)):
            return 0
        while True:
            lo=hi=0
            for z in F.all_coeffs():
                prod = (lo*l,lo*h,hi*l,hi*h)
                lo,hi = min(prod)+z,max(prod)+z
            if lo>0: return 1
            if hi<0: return -1
            l,h = chi.refine_root(l,h,eps=(h-l)/16)
    def D(i,j):
        return i*i*(one-u[j])-j*j*(one-u[i])
    return sp.factor(chi.as_expr()),box,[(i,sign(D(i,d-1)),sign(D(i,d))) for i in range(d//2+1,d-1)]

print("Distinct surviving arrays:", len(sources))
for (b,c),ids in sources.items():
    print("array",b,c,"number of realizations screened",len(ids),
          "first source (action,degree,rank,base,adjacent suborbit reps)",ids[0],
          "certificate (charpoly,theta1 isolation,interior signs)",certificate(b,c))
```
