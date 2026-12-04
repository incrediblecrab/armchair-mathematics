```python
from itertools import product, permutations, combinations
import numpy as np

# Sector boundary in cyclic order: 0=inner_i, 1=outer_i,
# 2=outer_{i+1}, 3=inner_{i+1}. Hub color is 0.
tiles = {
    "D02": [(0,1,2),(0,2,3)],
    "D13": [(0,1,3),(1,2,3)],
    "C": [(i,(i+1)%4,4) for i in range(4)],
    "O02": [(0,1,4),(0,4,3),(2,3,5),(2,5,1),(1,5,4),(3,4,5)]
}
tiles["O13"] = [tuple((i+1)%4 if i<4 else i for i in f) for f in tiles["O02"]]

M = [m for m in range(16) if m.bit_count()<3 or m==15]
L = len(M)
N = 3*4*L
sat = np.array([m if m.bit_count()<3 else 15 for m in range(16)])
ix = np.array([M.index(sat[m]) for m in range(16)])
join = np.array([[(m|t).bit_count()>=3 for t in M] for m in M])
down = np.array([[(m&t)==t for t in M] for m in M])
orders = []
for p0 in permutations((1,2,3)):
    p = (0,)+p0
    def pm(m):
        return sum(1<<p[j] for j in range(4) if (m>>j)&1)
    order = np.array([p[b]*L+M.index(pm(m)) for b in range(4) for m in M])
    orders.append(np.ix_((p[1]-1)*4*L+order, (p[2]-1)*4*L+order))

def relations(faces):
    n = 1+max(max(f) for f in faces)
    adj = [set() for _ in range(n)]
    for f in faces:
        for i,j in combinations(f,2):
            adj[i].add(j)
            adj[j].add(i)
    free = [i for i in range(n) if i not in (0,3)]
    A = np.empty((4**len(free),n),dtype=np.uint8)
    A[:,0], A[:,3] = 1,2  # expand all ordered distinct nonzero pairs later
    A[:,free] = np.array(list(product(range(4),repeat=len(free))))
    B = np.left_shift(np.uint8(1),A)
    base = np.column_stack([np.bitwise_or.reduce(B[:,list(nb)],axis=1) for nb in adj])
    fmask = [np.bitwise_or.reduce(B[:,list(f)],axis=1) for f in faces]
    pop = np.array([m.bit_count() for m in range(16)])
    for guard in range(1<<len(faces)):
        seen, ok = base.copy(), np.ones(len(A),dtype=bool)
        deg = [len(nb) for nb in adj]
        for j,f in enumerate(faces):
            if (guard>>j)&1:
                ok &= pop[fmask[j]]==3
                for v in f:
                    seen[:,v] |= 15^fmask[j]
                    deg[v] += 1
        for v in range(4,n):
            ok &= pop[seen[:,v]]>=min(deg[v],3)
        profile = np.zeros((4,4,L,L),dtype=bool)
        profile[A[ok,1],A[ok,2],ix[seen[ok,1]],ix[seen[ok,2]]] = True
        # A saturated mask means this side alone suffices. Allowing
        # under-reporting makes relation inclusion useful and is exact on cycles.
        block = (join @ profile @ down).transpose(0,2,1,3).reshape(4*L,4*L)
        T = np.zeros((N,N),dtype=bool)
        for o in orders:
            T[o] = block
        yield guard,int.from_bytes(np.packbits(T,bitorder="little").tobytes(),"little")

def minimal(xs):
    ans = []
    for x in sorted(set(xs),key=int.bit_count):
        if not any((x&y)==y for y in ans):
            ans.append(x)
    return ans

names = {}
for key,faces in tiles.items():
    for g,t in relations(faces):
        names.setdefault(t,[]).append((key,g))
hard = minimal(names)
print("alphabet, distinct transfers, inclusion-minimal:",sum(map(len,names.values())),len(names),len(hard))
print("minimal representatives:",[names[x][0] for x in hard])

rowmask = (1<<N)-1
rows = [[(t>>(N*i))&rowmask for i in range(N)] for t in hard]
cache = {}
def nextsets(x):
    if x not in cache:
        inds = []
        z = x
        while z:
            bit = z&-z
            inds.append(bit.bit_length()-1)
            z ^= bit
        ys = []
        for r in rows:
            w = 0
            for i in inds:
                w |= r[i]
            ys.append(w)
        cache[x] = minimal(ys)
    return cache[x]

# Search for a fixed seam state closing EVERY word of a given length.
# If lengths 3,4,5 all close at one state, concatenation covers every n>=3.
best = []
done = False
for b in (0,2,1):
    for m in (3,6,10,2,15):
        s = 1<<(b*L+M.index(m))   # inner color 1
        frontier = [s]
        good,stats = [],[]
        for n in range(1,9):
            frontier = minimal(y for x in frontier for y in nextsets(x))
            stats.append(len(frontier))
            if all(y&s for y in frontier):
                good.append(n)
            if set((3,4,5)) <= set(good) or frontier==[0] or len(frontier)>400:
                break
        print("seam (outer, mask)",(b,m),"universal lengths",good,"frontier sizes",stats)
        best.append((len(good),b,m,good))
        if set((3,4,5)) <= set(good):
            done = True
            break
    if done:
        break
print("unbounded all-word certificate:",done,"best:",max(best))
```
