```python
from itertools import product, combinations_with_replacement
from collections import Counter
import time
import numpy as np
import sympy as sp

U = np.array([[t.count(i) for i in range(5)]
              for t in combinations_with_replacement(range(5), 3)], dtype=int)
A_list = [(0,1,2,3,a) for a in (5,6,7,8)] + [
    (0,1,2,4,5),(0,1,2,4,7),(0,1,2,4,10),(0,1,2,5,6),(0,1,2,6,9)
] + [(0,1,0,a,b) for a,b in [(2,6),(2,9),(3,5),(3,11),(5,8)]]
P = np.array([(0,0,*p) for p in product(range(13),repeat=3)
              if all(p < tuple(k*i%13 for i in p) for k in (3,9))],dtype=int)
Z = [(1,0,0)]
for j in range(12):
    a,b,c = Z[-1]
    Z.append((c,(a+c)%3,b))
Z = np.array(Z,dtype=int)
tab = np.full(8192,3,dtype=int)
for n in Z:
    s = mask = sum(1<<int(i) for i in np.flatnonzero((Z@n)%3==0))
    while s:
        tab[s] = 2
        s = (s-1)&mask
tab[0] = 0
tab[1<<np.arange(13)] = 1

E = (P @ U.T)%13
masks = 1<<E
def groups(w):
    return [np.flatnonzero(w==q) for q in sorted(set(w))]
def rankcols(gs,ms):
    return sum(tab[np.bitwise_or.reduce(ms[:,g],axis=1)] for g in gs)

def kernel(gs,e):
    rows = []
    for g in gs:
        M = Z[e[g]].T.copy()
        piv = []
        for j in range(len(g)):
            i = len(piv)
            nz = np.flatnonzero(M[i:,j])
            if not len(nz): continue
            k = i+nz[0]
            M[[i,k]] = M[[k,i]]
            M[i] = M[i]*M[i,j]%3
            f = M[:,j].copy()
            f[i] = 0
            M[:] = (M-f[:,None]*M[i])%3
            piv.append(j)
        for j in range(len(g)):
            if j in piv: continue
            row = {int(g[j]):1}
            for i,k in enumerate(piv):
                if M[i,j]: row[int(g[k])] = int(-M[i,j])%3
            ids = list(row)
            assert not (sum(row[k]*Z[e[k]] for k in ids)%3).any()
            rows.append(row)
    return rows

supp = [sum(1<<int(i) for i in np.flatnonzero(u)) for u in U]
supports = [31]+sorted(range(1,31),key=int.bit_count)
def toric_curve(rows):
    for S in supports:
        if S.bit_count()<2: continue
        diffs = set()
        for row in rows:
            active = [k for k in row if supp[k]&S==supp[k]]
            if not active: continue
            if len(active)!=len(row): break
            diffs.update(tuple(U[k]-U[active[0]]) for k in active[1:])
        else:
            rho = sp.Matrix(list(diffs)).rank() if diffs else 0
            if rho < S.bit_count()-1:
                return S,rho
    return None

x = sp.symbols("x0:5")
def affine_chart(rows,j):
    mons = [0 if u[:j].sum() else sp.prod(x[i]**int(u[i]) for i in range(j+1,5))
            for u in U]
    eq = [sum(v*mons[k] for k,v in row.items()) for row in rows]
    if j==4: return 0 if any(int(f)%3 for f in eq) else 1
    vs = x[j+1:]
    G = sp.groebner(eq,*vs,order="grevlex",modulus=3)
    if G.contains(sp.Integer(1)): return 0
    if not G.is_zero_dimensional: return -1
    LM = [g.LM(order=G.order).exponents for g in G.polys]
    bounds = [min(t[i] for t in LM if t[i] and sum(t)==t[i]) for i in range(len(vs))]
    return sum(not any(all(a>=b for a,b in zip(m,t)) for t in LM)
               for m in product(*(range(b) for b in bounds)))

stats, vertex_hist, examples = Counter(), Counter(), {}
pending = []
for A in A_list:
    w = np.array(A)
    gs = groups((U@w)%13)
    ranks = rankcols(gs,masks)
    elig = np.flatnonzero((ranks<=25)&(rankcols(groups(w),1<<P)==5))
    for ix in elig:
        c = int(ranks[ix])
        p = tuple(map(int,P[ix]))
        rows = kernel(gs,E[ix])
        assert len(rows)==35-c
        vertices = tuple(i for i in range(5) if all(
            all(supp[k] != 1<<i for k in row) for row in rows))
        vertex_hist[c,len(vertices)] += 1
        cert = toric_curve(rows)
        if cert:
            kind = "torus curve" if cert[0]==31 else "boundary curve"
            stats[c,kind] += 1
            examples.setdefault((c,kind),(A,p,cert))
        else:
            pending.append((A,p,c,vertices,rows))
print("coordinate vertex counts (rank, number of vertices):",sorted(vertex_hist.items()))
print("toric obstructions (rank, kind):",sorted(stats.items()))
print("sample obstructions (support bitmask, lattice rank):",sorted(examples.items()))
print("GB jobs by rank:",sorted(Counter(t[2] for t in pending).items()),flush=True)
assert sum(stats.values())+len(pending)==254

start = time.monotonic()
finite = []
done = 0
for A,p,c,vertices,rows in sorted(pending,key=lambda t:(t[2],-len(t[3]),t[0],t[1])):
    if time.monotonic()-start>215: break
    lens = []
    for j in (3,2,1,0,4):
        n = affine_chart(rows,j)
        lens.append((j,n))
        if n<0: break
    if n<0:
        stats[c,"GB curve in chart "+str(j)] += 1
        examples.setdefault((c,"GB curve"),(A,p,j))
    else:
        stats[c,"finite"] += 1
        finite.append((A,p,c,vertices,tuple(sorted(lens))))
    done += 1
print("GB jobs completed:",done,"of",len(pending))
print("overall classification:",sorted(stats.items()))
print("finite cases (weight, seed, rank, vertices, chart lengths):",finite)
print("sample GB curve cases:",[(k,v) for k,v in examples.items() if k[1]=="GB curve"])
```
