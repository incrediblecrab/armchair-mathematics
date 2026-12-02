```python
from itertools import combinations, permutations
from math import comb
import networkx as nx
import numpy as np
import sympy as sp

edges = list(combinations(range(7), 2))
idx = {e:i for i,e in enumerate(edges)}
E = (1 << 21) - 1
graphs = [g for g in nx.graph_atlas_g() if len(g) == 7]
masks = [sum(1 << idx[tuple(sorted(e))] for e in g.edges) for g in graphs]
assert len(masks) == len(set(masks)) == 1044

# All 5040 images of any mask, via three seven-edge lookup tables.
images = np.array([[1 << idx[tuple(sorted((p[u], p[v])))] for u,v in edges]
                   for p in permutations(range(7))], dtype=np.int32).T
lut = np.zeros((3, 128, images.shape[1]), dtype=np.int32)
for j in range(3):
    for a in range(1,128):
        b = a & -a
        lut[j,a] = lut[j,a-b] | images[7*j+b.bit_length()-1]
orb = np.full(E+1, -1, dtype=np.int16)
for i,m in enumerate(masks):
    dest = lut[0,m&127] | lut[1,(m>>7)&127] | lut[2,m>>14]
    orb[dest] = i
assert orb.min() >= 0
sizes = np.bincount(orb)
assert sum(map(int,sizes)) == 2**21

# N[i,j] counts actual subsets of representative i in orbit j.
N = []
for m in masks:
    sub = np.empty(1 << m.bit_count(), dtype=np.int32)
    sub[0] = 0
    n = 1
    while m:
        b = m & -m
        sub[n:2*n] = sub[:n] | b
        n *= 2
        m -= b
    cnt = np.bincount(orb[sub], minlength=len(graphs))
    N.append([(int(j),int(cnt[j])) for j in np.flatnonzero(cnt)])

constraints = []
for n in range(2,8):
    for s in combinations(range(7),n):
        w = sum(1 << idx[e] for e in combinations(s,2))
        constraints.append((w,2*n-3))
checks = [[(w,c) for w,c in constraints if w & (1<<i)] for i in range(21)]
def laman_rank(m):
    basis = 0
    while m:
        b = m & -m
        if all((basis & w).bit_count() < c for w,c in checks[b.bit_length()-1]):
            basis |= b
        m -= b
    return basis.bit_count()

graphic = [7-nx.number_connected_components(g) for g in graphs]
rigid = list(map(laman_rank,masks))
top = int(orb[E])
bot = int(orb[0])
assert (graphic[top],rigid[top]) == (6,11)
t = sp.symbols("t")

def variations(seq):
    seq = [int(sp.sign(a)) for a in seq if a]
    return sum(a != b for a,b in zip(seq,seq[1:]))

for k in range(1,5):
    h = [min(l,g+k) for l,g in zip(rigid,graphic)]
    rank = [m.bit_count()+h[orb[E^m]]-h[top] for m in masks]
    r = rank[top]
    flat = [all(rank[orb[m | (1<<i)]] > rank[j] for i in range(21)
                if not m & (1<<i)) for j,m in enumerate(masks)]
    assert flat[bot] and flat[top] and r == 15-k

    # F = B^{-1}, computed from F B = I in the bottom row.
    F = {}
    mu = {}
    for i in sorted((i for i in range(len(masks)) if flat[i]),key=rank.__getitem__):
        a = rank[i]
        if i == bot:
            F[i],mu[i] = [1],1
            continue
        grouped = [[0]*(b+1) for b in range(a)]
        mu[i] = 0
        for j,c in N[i]:
            if j == i or not flat[j]:
                continue
            b = rank[j]
            mu[i] -= c*mu[j]
            for u,v in enumerate(F[j]):
                grouped[b][u] += c*v
        f = [0]*(a+1)
        for b,s in enumerate(grouped):
            d = a-b
            sign = (-1)**(d+1)
            for u,v in enumerate(s):
                for q in range(u,u+d+1):
                    f[q] += sign*v
        F[i] = f

    H = [0]*(r+1)
    for j,c in N[top]:
        if flat[j]:
            d = r-rank[j]
            for u,v in enumerate(F[j]):
                H[u+d] += c*(-1)**d*v
    assert H.pop() == 0 and H == H[::-1] and H[0] == (-1)**r*mu[top]
    gam = []
    rem = H.copy()
    for j in range((r-1)//2+1):
        gam.append(rem[j])
        for a in range(r-2*j):
            rem[a+j] -= gam[-1]*comb(r-1-2*j,a)
    assert not any(rem)
    G = sp.Poly.from_list(gam[::-1],t,domain=sp.QQ)
    sq = G.sqf_part()
    st = sq.sturm()
    V = (variations([s.LC()*(-1)**s.degree() for s in st]),
         variations([s.eval(0) for s in st]))
    print("K7 dual lift",k,"rank",r,"flat orbits",len(F),
          "labeled flats",sum(int(sizes[i]) for i in F),
          "\nH ascending",H,"\ngamma ascending",gam,
          "\nsquarefree degree",sq.degree(),"Sturm(-inf,0)",V,flush=True)
    if r == 11:
        for ds in ((1,2,7,35),(1,2,9,48),(1,2,10,59)):
            print("denominators",ds,"scaled G(-1/d)",
                  [sum(v*(-1)**j*d**(G.degree()-j) for j,v in enumerate(gam))
                   for d in ds],flush=True)
```
