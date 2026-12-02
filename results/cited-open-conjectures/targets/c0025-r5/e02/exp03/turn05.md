```python
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import numpy as np

# The Co2 class equation from run 4 lacks exactly this many elements.
G = 42305421312000
residual = 48964608000
assert G == 864 * residual
I = np.arange(24)
work = Path("mathieu_classes_f0apym_z")
inp = work / "Co2.bin"
archive = Path("mathieu_Co2_m2nyua03.npz")

def rebuild():
    from sympy.combinatorics import Permutation, PermutationGroup
    v = np.ones(24, dtype=np.int16)
    v[23] = -3
    if archive.is_file():
        with np.load(archive, allow_pickle=False) as f:
            Y, gs = f["X"], list(f["gens"])
    else:
        C = [0]
        poly = sum(1 << i for i in [0,1,5,6,7,9,11])
        for j in range(12):
            C += [u ^ (poly << j) for u in C]
        C = [u | ((u.bit_count() % 2) << 23) for u in C]
        octads = [u for u in C if u.bit_count() == 8]
        def bits(u):
            return [i for i in range(24) if u >> i & 1]
        def translation(o):
            lab = {i:0 for i in bits(((1 << 24)-1) ^ o)}
            k = 0
            for u in C:
                if u & o:
                    continue
                new = {i:x | (((u >> i) & 1) << k) for i,x in lab.items()}
                if len(set(new.values())) == 2**(k+1):
                    lab = new
                    k += 1
                    if k == 4:
                        break
            inv = {x:i for i,x in lab.items()}
            return tuple(inv[lab[i]^1] if i in lab else i for i in range(24))
        c = tuple((i+1)%23 if i < 23 else i for i in range(24))
        t = translation(next(o for o in octads if o >> 23))
        t2 = translation(next(o for o in octads if not o >> 23))
        T = {t}
        todo = deque([t])
        gg = [(q,tuple(np.argsort(q))) for q in (c,t,t2)]
        while todo:
            h = todo.popleft()
            for q,qi in gg:
                k = tuple(q[h[qi[i]]] for i in range(24))
                if k not in T:
                    T.add(k)
                    todo.append(k)
        T = sorted(T)
        signs = np.array([[1-2*((u>>i)&1) for i in range(24)] for u in C], np.int8)
        chunks = []
        def select(z):
            chunks.append(z[z @ v == -16])
        for i,j in combinations(range(24),2):
            z = np.zeros((4,24),np.int8)
            z[:,[i,j]] = list(product((-4,4),repeat=2))
            select(z)
        sg = [p for p in product((-2,2),repeat=8) if sum(p)%8 == 0]
        for o in octads:
            z = np.zeros((len(sg),24),np.int8)
            z[:,bits(o)] = sg
            select(z)
        for i in range(24):
            z = signs.copy()
            z[:,i] *= -3
            select(z)
        Y = np.concatenate(chunks)
        assert len(Y) == 4600
        pos = {r.tobytes():j for j,r in enumerate(Y)}
        E = np.eye(24,dtype=np.int16)
        def act(mat):
            z = Y.astype(np.int16) @ mat
            assert np.all(z % 4 == 0)
            return np.array([pos[r.tobytes()] for r in (z//4).astype(np.int8)])
        gs = [act(4*E[list(q)]) for q in (c,t)]
        rng = np.random.default_rng(224)
        done = False
        for attempt in range(100):
            tet = sum(1 << int(i) for i in rng.choice(24,4,replace=False))
            blocks = [bits(tet)] + [bits(o^tet) for o in octads if o&tet == tet]
            R = 2*E.copy()
            for b in blocks:
                R[np.ix_(b,b)] -= 1
            R[blocks[0],:] *= -1
            A = signs[rng.choice([i for i,u in enumerate(C) if (tet&u).bit_count()%2])]
            K = A[:,None]*R
            U = v @ K
            mask = sum(1 << i for i in range(24) if U[i])
            signmap = {u&mask:j for j,u in enumerate(C)}
            for j in rng.permutation(len(T)):
                q = list(T[j])
                if not np.array_equal(abs(U[q]),abs(U)):
                    continue
                need = sum(1 << i for i in range(24) if U[q[i]] != U[i])
                if need not in signmap:
                    continue
                mat = K @ (signs[signmap[need]][:,None]*E[q]) @ K.T
                if np.count_nonzero(mat) == 24:
                    continue
                assert np.array_equal(v @ mat,4*v)
                new = act(mat)
                size = int(PermutationGroup([Permutation(g.tolist()) for g in gs+[new]]).order())
                assert G % size == 0
                if size > 10200960:
                    gs.append(new)
                if size == G:
                    done = True
                    break
            if done:
                break
        assert done
    pos = {r.tobytes():j for j,r in enumerate(Y)}
    mate = np.array([pos[r.tobytes()] for r in (-Y-v).astype(Y.dtype)])
    lo = np.minimum(np.arange(len(Y)),mate)
    sel = np.unique(lo)
    ren = np.searchsorted(sel,lo)
    gs = [ren[g[sel]] for g in gs]
    P = PermutationGroup([Permutation(g.tolist()) for g in gs])
    assert P.order() == G
    Z = 2*Y[sel].astype(np.int16)+v
    return np.abs(Z@Z.T).astype(np.uint8), list(P.base), [np.array(g.array_form,np.uint16) for g in P.strong_gens]

if inp.is_file():
    with inp.open("rb") as f:
        n,nb,ns,nh = map(int,np.fromfile(f,np.int32,4))
        assert n == 2300 and 1 <= nb <= 24
        base = np.fromfile(f,np.int32,nb).tolist()
        gram = np.fromfile(f,np.uint8,n*n).reshape(n,n)
        strong = list(np.fromfile(f,np.uint16,ns*n).reshape(ns,n))
else:
    gram,base,strong = rebuild()

n = len(gram)
ident = np.arange(n,dtype=np.uint16)
chain = []
size = 1
for d,p in enumerate(base):
    gens = [g for g in strong if all(g[b] == b for b in base[:d])]
    orb = [p]
    tr = {p:ident}
    for j in orb:
        for g in gens:
            k = int(g[j])
            if k not in tr:
                tr[k] = g[tr[j]]
                orb.append(k)
    chain.append((np.array(orb),tr))
    size *= len(orb)
assert size == G
assert all(np.array_equal(gram[np.ix_(g,g)],gram) for g in strong)
print("Co2 stabilizer-chain orbit lengths:",[len(o) for o,_ in chain],flush=True)

def colors(rows):
    a = np.ascontiguousarray(rows)
    key = a.view(np.dtype((np.void,a.dtype.itemsize*a.shape[1]))).ravel()
    vals,col,cnt = np.unique(key,return_inverse=True,return_counts=True)
    return (vals.tobytes(),cnt.tobytes()),col.ravel(),cnt

def cycle(a,p):
    r = [p]
    j = int(a[p])
    while j != p:
        r.append(j)
        j = int(a[j])
    return r

def centralizer(a,col,cnt):
    # Adapt the base by a group conjugation, then exhaust all chain paths
    # compatible with commuting. Gram conditions only prune; leaves test equality.
    extra = [col]
    budget = 120
    for i in np.argsort(cnt):
        if cnt[i] > budget:
            break
        budget -= cnt[i]
        z = gram[:,col == i]
        for k in np.unique(z):
            extra.append(np.count_nonzero(z == k,axis=1))
    _,col,_ = colors(np.column_stack(extra).astype(np.int32))
    t = ident
    anchors = []
    for p,(orb,tr) in zip(base,chain):
        q = t[orb]
        rows = np.column_stack((col[q],gram[np.ix_(q,anchors)]))
        _,labels,counts = colors(rows.astype(np.int32))
        j = int(orb[np.argmin(counts[labels])])
        anchors.extend(cycle(a,int(t[j])))
        t = t[tr[j]]
    b = np.argsort(t)[a[t]]
    col = col[t]
    sources = []
    r = []
    for p in base:
        sources.append(list(r))
        r.extend(cycle(b,p))
    def walk(d,t,dest):
        if d == len(base):
            return int(np.array_equal(t[b],b[t]))
        p = base[d]
        orb,tr = chain[d]
        q = t[orb]
        ok = col[q] == col[p]
        if dest:
            ii = np.flatnonzero(ok)
            ok[ii] = np.all(gram[np.ix_(q[ii],dest)] == gram[p,sources[d]],axis=1)
        return sum(walk(d+1,t[tr[int(j)]],dest+cycle(b,int(t[j]))) for j in orb[ok])
    return walk(0,ident,[])

rng = np.random.default_rng(32589)
seen = Counter()
found = False
for draw in range(1,100001):
    a = ident
    for orb,tr in chain:
        a = a[tr[int(orb[rng.integers(len(orb))])]]
    a2 = a[a]
    a4 = a2[a2]
    a6 = a2[a4]
    if not np.array_equal(a6[a6],ident) or np.array_equal(a6,ident) or np.array_equal(a4,ident):
        continue
    cols = []
    b = ident
    for _ in range(12):
        cols.append(gram[ident,b])
        b = a[b]
    key,col,cnt = colors(np.column_stack(cols))
    seen[key] += 1
    if seen[key] != 1 and (draw < 5000 or seen[key]%8):
        continue
    z = centralizer(a,col,cnt)
    assert G%z == 0
    if seen[key] == 1 or z == 864:
        print("order 12 draw",draw,"centralizer",z,"class size",G//z,flush=True)
    if z == 864:
        assert G//z == residual
        found = True
        break
assert found, "Residual not identified; do not assume its order."

# Summarize the disjoint missed classes, recording (order,centralizer,multiplicity).
A2 = [(9,54,1),(10,40,1),(10,60,1),(10,120,1),(12,48,2),(12,96,2),
      (12,288,3),(12,864,1),(16,32,2),(18,18,1),(20,20,2),(24,24,2),
      (28,28,1),(30,30,3)]
S2 = [(2,1474560,1),(2,743178240,1),(3,466560,1),(4,1280,1),(4,6144,1),
      (4,49152,1),(4,73728,1),(4,122880,1),(4,3096576,1),(5,3000,1),
      (6,288,1),(6,3456,1),(6,4320,1),(6,5184,1),(6,5760,1),(8,256,1),
      (8,512,2),(8,768,2),(14,56,1),(15,30,2)]
def mass(rows):
    assert all(G%z == 0 for o,z,m in rows)
    return sum((G//z)*m for o,z,m in rows)
assert mass(A2)+mass(S2) == 28781154307829
print("Co2 absent-order classes:",A2,"\nCo2 shared-order misses:",S2)
for name,N,L,S in [("HS",44352000,15523200,7039494),
                    ("McL",898128000,419364000,3723104),
                    ("Co2",G,mass(A2),mass(S2)),
                    ("Co3",495766656000,273410899200,34128517754)]:
    D = L+S
    print(name,"L",L,"S",S,"D",D,"L/|G|",Fraction(L,N),"delta",Fraction(D,N),
          "order-only margin",325*L-89*N,"full margin",325*D-89*N,flush=True)

for p in [work/f for f in ("HS.bin","McL.bin","Co2.bin","Co3.bin","classes.cpp","classes")]:
    p.unlink(missing_ok=True)
if work.is_dir() and not any(work.iterdir()):
    work.rmdir()
for suffix in ("HS_87ncl80s","McL_s59jhf79","Co2_m2nyua03","Co3_j7cjbgga"):
    Path("mathieu_"+suffix+".npz").unlink(missing_ok=True)
```
