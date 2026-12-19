```python
from itertools import combinations
from collections import Counter, deque
from pathlib import Path
import tempfile, pickle, time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

work = Path(tempfile.mkdtemp(prefix="s16_three_centers_"))
print("checkpoint:", work, flush=True)
start = time.monotonic()
N = 16
I = tuple(range(N))
T = list(combinations(I, 2))
U = [(), (5,), (4,2), (3,3), (3,2,2), (2,2,2,2)]
G = [(4,), (3,2), (2,2,2)]
bad = {(3,), (2,2)}

def perm(shape, labels):
    p = list(I)
    at = 0
    for length in shape:
        c = labels[at:at+length]
        for a,b in zip(c,c[1:]+c[:1]):
            p[a] = b
        at += length
    return tuple(p)

def typ(p):
    seen = 0
    lengths = []
    for i,j in enumerate(p):
        if i == j or seen >> i & 1:
            continue
        a, k = i, 0
        while not (seen >> a & 1):
            seen |= 1 << a
            a = p[a]
            k += 1
        lengths.append(k)
    return tuple(sorted(lengths, reverse=True))

def centralizer_gens(shape):
    m = sum(shape)
    cycles, gens, at = [], [], 0
    for k in shape:
        c = list(range(at,at+k))
        g = list(range(m))
        for a,b in zip(c,c[1:]+c[:1]):
            g[a] = b
        gens.append(tuple(g))
        if cycles and len(cycles[-1]) == k:
            g = list(range(m))
            for a,b in zip(cycles[-1],c):
                g[a],g[b] = b,a
            gens.append(tuple(g))
        cycles.append(c)
        at += k
    return gens

def placements(s,h):
    # Partial bijections of supports, modulo both cycle centralizers.
    m,k = sum(s),sum(h)
    sg = [p+(-1,) for p in centralizer_gens(s)]
    hg = centralizer_gens(h)
    base = (-1,)*k
    seen = {base}
    reps = deque([base])
    while reps:
        b = reps.popleft()
        fresh = iter(range(m,m+k))
        yield tuple(x if x >= 0 else next(fresh) for x in b)
        for i,x in enumerate(b):
            if x != -1:
                continue
            for y in range(m):
                if y in b:
                    continue
                cand = b[:i]+(y,)+b[i+1:]
                if cand in seen:
                    continue
                seen.add(cand)
                reps.append(cand)
                orbit = [cand]
                while orbit:
                    z = orbit.pop()
                    nxt = [tuple(p[a] for a in z) for p in sg]
                    nxt.extend(tuple(z[a] for a in p) for p in hg)
                    for w in nxt:
                        if w not in seen:
                            seen.add(w)
                            orbit.append(w)

def mul(a,b):
    return tuple(b[x] for x in a)

def swap(p,i,j):
    q = list(p)
    q[i],q[j] = q[j],q[i]
    return tuple(q)

def moment(a,b,c):
    if a in bad or b in bad or c in bad:
        return None
    if () in (a,b,c):
        return ("q",max((a,b,c), key=len))
    return ("x",)+tuple(sorted((a,b,c)))

var = {}
def vid(key):
    return var.setdefault(key,len(var))

rows, rhs, representatives = [], [], []
for s in U:
    u = perm(s, I)
    ui = tuple(u.index(i) for i in I)
    stats = []
    for h in G:
        nr = 0
        for labels in placements(s,h):
            g = perm(h,labels)
            representatives.append((s,h,u,g))
            nr += 1
            r = Counter()
            gu = mul(g,ui)
            for i,j in T:
                b = typ(swap(g,i,j))
                c = typ(swap(gu,i,j))
                key = moment(s,b,c)
                if key is not None:
                    r[vid(key)] += 1
            if s:
                r[vid(("q",s))] -= 1
            rows.append(dict((i,v) for i,v in r.items() if v))
            rhs.append(int(not s))
        stats.append(nr)
    print("pin",s,"coverage row orbits",stats,flush=True)

# The identity pin produces only q(v) terms; pinned distance-two rows are 0=0.
assert ("q",()) not in var
ijv = [(i,j,v) for i,r in enumerate(rows) for j,v in r.items()]
ii,jj,vv = zip(*ijv)
A = coo_matrix((vv,(ii,jj)),shape=(len(rows),len(var)),dtype=np.int64).tocsr()
b = np.array(rhs,dtype=np.int64)
keys = list(var)
with (work/"base.pkl").open("wb") as f:
    pickle.dump((representatives,keys,A,b),f)
res = linprog(np.zeros(len(keys)),A_eq=A,b_eq=b,bounds=(0,1),method="highs")
print("edge-type ansatz:",A.shape,"nonzeros",A.nnz,"distinct rows",
      len({(tuple(sorted(r.items())),v) for r,v in zip(rows,rhs)}))
print("LP search:",res.status,res.message)
if res.success:
    print("q:",[(k[1],res.x[i]) for i,k in enumerate(keys) if k[0]=="q"])
    np.save(work/"coarse.npy",res.x)
print("seconds",round(time.monotonic()-start,2))
```
