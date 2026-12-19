```python
from itertools import combinations, permutations, product
from collections import Counter
import os, pickle, tempfile
import numpy as np

P = [sum(1 << x for x in s) for s in combinations(range(5), 2)]
adj = np.array([[not (a & b) for b in P] for a in P])
walk = [np.eye(10, dtype=bool)]
for _ in range(6):
    walk.append(walk[-1] @ adj)
edge_ok = [walk[2*d] & walk[7-2*d] for d in (1, 2, 3)]

def signature(t):
    return tuple(sorted(sum(((P[a] >> c) & 1) << i for i, a in enumerate(t))
                        for c in range(5)))
triples = list(product(range(10), repeat=3))
sigs = sorted({signature(t) for t in triples})
orbit = np.array([sigs.index(signature(t)) for t in triples]).reshape(10,10,10)
group = []
for p in permutations(range(5)):
    group.append(tuple(P.index(sum(1 << p[c] for c in range(5) if a >> c & 1))
                       for a in P))

def color_reps(n):
    rows = []
    def visit(t, stab):
        if len(t) == n:
            rows.append(t)
            return
        for a in range(10):
            if all(p[a] >= a for p in stab):
                visit(t + (a,), [p for p in stab if p[a] == a])
    visit((), group)
    return np.array(rows, dtype=np.uint8)

def packed(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def tricode(a,b,c):
    return 9*a + 3*b + c

full = {}
for x,y,z in product(range(3), repeat=3):
    d = (x+1,y+1,z+1)
    if 2*max(d) <= sum(d) <= 7:
        m = 0
        for a,b,c in triples:
            if edge_ok[x][a,b] and edge_ok[y][a,c] and edge_ok[z][b,c]:
                m |= 1 << int(orbit[a,b,c])
        full[tricode(x,y,z)] = m

def geometry(n):
    E = [e for e in combinations(range(n),2) if n == 4 or e[1]-e[0] != 3]
    F = (list(combinations(range(4),3)) if n == 4 else
         list(product((0,3),(1,4),(2,5))))
    def eid(a,b):
        return E.index(tuple(sorted((a,b))))
    FE = [tuple(eid(i,j) for i,j in combinations(f,2)) for f in F]
    N = 3**len(E)
    seq = np.arange(N, dtype=np.int32)
    D = np.column_stack([(seq // 3**i % 3).astype(np.uint8) for i in range(len(E))])
    ft = np.column_stack([tricode(D[:,i],D[:,j],D[:,k]) for i,j,k in FE])
    ok = np.isin(ft, list(full)).all(axis=1)
    # Besides the faces, the only induced cycles are the three antipodal squares.
    if n == 6:
        for i,j in combinations(range(3),2):
            s = (i,j,i+3,j+3)
            ev = 2*(1+D[:,[eid(s[h],s[(h+1)%4]) for h in range(4)]])
            for w in product((0,1), repeat=4):
                if sum(w)%2:
                    ok &= np.where(w,7-ev,ev).sum(axis=1) >= 7
    D, ft = D[ok], ft[ok]
    C = color_reps(n)
    eb = [[packed(edge_ok[d][C[:,i],C[:,j]]) for d in range(3)] for i,j in E]
    fb = []
    for i,j,k in F:
        o = orbit[C[:,i],C[:,j],C[:,k]]
        fb.append([packed(o == h) for h in range(len(sigs))])
    return dict(E=E,F=F,FE=FE,D=D,ft=ft,eb=eb,fb=fb,reps=len(C))

def bare(g):
    counts = {t:Counter() for t in full}
    witness = {}
    outer = {t:[(1<<h,b) for h,b in enumerate(g["fb"][0]) if m>>h & 1]
             for t,m in full.items()}
    for row,t in zip(g["D"],g["ft"][:,0].tolist()):
        d = row.tobytes()
        e = g["eb"]
        colors = e[0][d[0]]
        for j in range(1,len(d)):
            colors &= e[j][d[j]]
        m = sum(bit for bit,b in outer[t] if colors & b)
        counts[t][m] += 1
        witness.setdefault((t,m), d)
    return counts,witness

def minima(seq):
    s = set(seq)
    return sorted(m for m in s if not any((v & m) == v for v in s if v != m))

pieces = {}
data = {}
for n in (4,6):
    pieces[n] = geometry(n)
    data[n] = bare(pieces[n])
    print("piece vertices, labelled metrics, coloring orbits, distinct (metric,mask):",
          n, len(pieces[n]["D"]), pieces[n]["reps"], sum(map(len,data[n][0].values())),
          flush=True)

oct_counts = data[6][0]
meet = Counter()
for hist in oct_counts.values():
    for m,c in hist.items():
        for v,b in hist.items():
            meet[(m & v).bit_count()] += c*b
print("ordered bare octahedron pairs by number of shared orbits:", sorted(meet.items()))
print("metric digits are d, in edge order ab,ac,bc; masks use sorted incidence signatures")
for t,m in full.items():
    digits = (t//9+1,t//3%3+1,t%3+1)
    both = minima([m,*data[4][0][t],*oct_counts[t]])
    print(digits, "empty-interior mask", m, "bare minima", both)

directory = tempfile.mkdtemp(prefix="triangle-mask-")
path = os.path.join(directory, "bare.pkl")
with open(path,"xb") as out:
    pickle.dump((sigs,full,pieces,data),out,protocol=5)
print("state for the saturation run:", path, flush=True)
```
