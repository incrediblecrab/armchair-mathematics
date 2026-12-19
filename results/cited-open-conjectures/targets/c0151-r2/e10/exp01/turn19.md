```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import networkx as nx
import numpy as np
import sympy as sp

# Determine the sharp first-order approach to 9/16 over ALL admissible
# 11-type masks and ALL assignments of bags in {1,k}, as k -> infinity.
masks = [int(s,16) for s in """
7d6fff868dcdf7 7bebf784cbef5f 7b8fff86cdcdf7 7badff86cdadf7 377ffbc748ef6f
555fff84ebef6f 7cf6ff868dedf7 7cf7ff86cdadb7 779fbf86c9eeef 77b7ff86cdac77
73b7ff86cdad77 7795ff86cdedf7 739ffb86cdedef 3fdbffc74ced77 4fd7ffc74cedf7
7758ff86ededf7 5d7cffc66dedf7 5bddfb86cdeddf 3ddefb86cdeddf 757efb86cdeddf
67fdfb86c9eedf 3ddff786cdadef 77bdfb86c9eedf 7cfffb8689eeef 5bfefb84cbef5f
3dfef7868dedef 3dbeff86cdadaf 77bffb86cdacef 73bffb86cdadef 7cdffb86c9eeef
39beff86cdadef 339fff86cdedef 79eff786c9eedf 3afffbc74ced6f 3fdfdfc74ced6f
3d9fffc74ced6f 77b7ffc669eeaf 3bafffc669efaf 597effc66dedef 4b5fffc74cedef
6cfdffc66dedaf 1fb7ef86cdadbf 5bfbfb84cbef5f 3fdbffc74ced1f 2fdbffc74ced9f
3bdbffc74ced5f 6cfffbc66dedaf 3d5cff86ededef 1abfffc669efaf 3dbeffc66dedaf
2ddeffc66dedef
""".split()]

def unpack(t,m):
    A = np.zeros((t,t),dtype=np.int64)
    for k,(i,j) in enumerate(combinations(range(t),2)):
        A[i,j] = A[j,i] = m>>k&1
    return A

def pack(A):
    return sum(int(A[i,j])<<k for k,(i,j) in enumerate(combinations(range(len(A)),2)))

reps = [unpack(11,m) for m in masks]
clones = []
for m in (0xf7ff8d376ef,0x16fff89af7af,0xf77f8db76ef,0x1ceff8db76ef,
          0x6fffcebb66f,0xfffb8d35ebf):
    A = unpack(10,m)
    for i in range(10):
        p = list(range(10))+[i]
        B = A[np.ix_(p,p)]
        g = nx.from_numpy_array(B)
        if not any(nx.is_isomorphic(g,g0) for g0 in clones):
            clones.append(g)
            reps.append(B)
assert len(reps)==83

t = 11
N = 1<<t
idx = np.arange(N)
inc = ((idx[:,None]>>np.arange(t))&1).astype(np.int64)
sizes = inc.sum(axis=1)
stats = Counter()
counts = {4:Counter(),8:Counter()}
mins = {}
winners = {}
strict_gap = F(9,16)
def note_gap(g):
    global strict_gap
    assert g>0
    strict_gap = min(strict_gap,g)

def strict(A,optional):
    # All unweighted spanning subgraphs of this heavy core must have
    # a strict leading-order gap. No energy monotonicity assumption.
    stats["heavy-core Gram nodes"] += 1
    h = len(A)
    den = 2048
    e,V = np.linalg.eigh(A)
    X = np.rint(den*V*np.sqrt(np.maximum(-e,0))).astype(np.int64)
    G = (X@X.T).astype(object)
    R = (den**2*A+G)**2
    delta = [2*int(G[i,j]**2-R[i,j]) for i,j in optional]
    upper = F(int(R.sum())+sum(max(0,x) for x in delta),den**4*h*h)
    if upper<F(9,16):
        note_gap(F(9,16)-upper)
        return
    if not optional:
        p = sp.Matrix(A.tolist()).charpoly().as_poly()
        roots = p.intervals(eps=sp.Rational(1,10**18))
        assert sum(m for _,m in roots)==h
        hi = sum(b*b*m for (a,b),m in roots if b>0)
        note_gap(F(9,16)-F(hi)/h**2)
        return
    j = max(range(len(delta)),key=delta.__getitem__)
    i,l = optional[j]
    E = optional[:j]+optional[j+1:]
    strict(A,E)
    B = A.copy()
    B[i,l] = B[l,i] = 0
    strict(B,E)

def analyze_core(A,s):
    H = np.flatnonzero(inc[s])
    d = len(H)//4
    B = A[np.ix_(H,H)]
    parts = np.unique(1-B,axis=0)
    assert (len(parts)==4 and (parts.sum(axis=0)==1).all()
            and (parts.sum(axis=1)==d).all())
    # If even one heavy edge is deleted, chi<=4 and the Ando-Lin
    # density upper bound drops by at least 3/(2 h^2).
    note_gap(F(3,2*len(H)**2))
    L = np.flatnonzero(1-inc[s])
    profiles = A[np.ix_(L,H)]@parts.T
    assert all(min(a)==0 for a in profiles)
    h,q = len(H),len(L)
    # On a balanced core T_4(h), the leading positive eigenvalue is
    # 3dk + sum_x j_x^2/(3dh) + o(1). The heavy nullspace gives
    # positive eigenvalues of order sqrt(k): their squared contribution
    # divided by k tends to ||P_null U||_F^2, U = A[heavy,light].
    # Thus D/k tends to the following rational number. Cross-edge
    # deletion strictly increases it: adding one incidence in a part
    # with a<d old incidences increases the energy coefficient by
    # 1+(2j-4a-1)/(2d) >= 1/(2d). Light-light edges do not affect it.
    cost = F(9*h*q,8)
    for a in profiles:
        j = int(a.sum())
        cost -= F(2*j*j,h)+j-F(int(a@a),d)
    coeff = cost/h**2
    counts[h][coeff] += 1
    if h not in mins or coeff<mins[h]:
        mins[h] = coeff
        winners[h] = pack(A),hex(s),profiles.tolist()
    return coeff

for A in reps:
    adj = A@(1<<np.arange(t))
    d = np.zeros(N,dtype=np.int8)
    for i in range(t):
        k = 1<<i
        d[k:2*k] = np.maximum(d[:k],1+d[idx[:k]&int(adj[i])])
    assert d[-1]==4 and not any(np.any((d<=k)&(d[::-1]<=4-k)) for k in (1,2))
    assert all(d[int(adj[i]&adj[j])]>=3 for i,j in combinations(range(t),2) if not A[i,j])
    # Exact chromatic DP: add an independent color class containing
    # the least vertex of the remaining set.
    independent = np.flatnonzero(d==1).tolist()
    groups = [[x for x in independent if x>>i&1] for i in range(t)]
    chi = [0]*N
    for s in range(1,N):
        i = (s&-s).bit_length()-1
        chi[s] = 1+min(chi[s^x] for x in groups[i] if s&x==x)
    e2 = ((inc@A)*inc).sum(axis=1)
    for s in range(1,N):
        h,c,u = int(sizes[s]),chi[s],int(e2[s])
        if 16*(c-1)*u < 9*c*h*h:
            note_gap(F(9,16)-F((c-1)*u,c*h*h))
            stats["strict heavy-core density prunes"] += 1
        elif c<=4 and 4*u==3*h*h:
            assert h in (4,8)
            analyze_core(A,s)
            stats["balanced heavy cores"] += 1
        else:
            p = np.flatnonzero(inc[s])
            B = A[np.ix_(p,p)]
            strict(B,[(i,j) for i,j in combinations(range(h),2) if B[i,j]])
            stats["strict heavy cores by Gram"] += 1

assert sum(stats[key] for key in ("strict heavy-core density prunes","balanced heavy cores",
                                  "strict heavy cores by Gram"))==83*(N-1)
print("exhaustive 83-envelope/nonempty-heavy-set census",dict(stats),
      "uniform lower bound on limiting normalized gap of all nonbalanced cores",strict_gap)
for h in (4,8):
    c = mins[h]
    m,s,p = winners[h]
    print("balanced heavy order",h,"envelope/core pairs",sum(counts[h].values()),
          "least limit k*(9/16-s+/n²)",c,"pairs attaining",counts[h][c],
          "next distinct coefficient",next((v for v in sorted(counts[h]) if v>c),None),
          "attainer mask",hex(m),"heavy bitset",s,"light-to-part profiles",p)

m = 0x7e2d7dc76eeeef
s = sum(1<<i for i in (0,1,2,3,7,8,9,10))
A = unpack(11,m)
assert any(np.array_equal(A,B) for B in reps)
print("finite-ratio leader asymptotic coefficient",analyze_core(A,s))
k,x = sp.symbols("k x")
p = (sp.Matrix(A.tolist())*sp.diag(*[k if s>>i&1 else 1 for i in range(t)])).charpoly(x)
print("leader quotient characteristic polynomial",sp.factor(p.as_expr()),flush=True)
```
