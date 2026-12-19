```python
from itertools import combinations
from collections import deque, Counter
from pathlib import Path
from tempfile import mkdtemp
import json
from time import monotonic

start = monotonic()
work = Path(mkdtemp(prefix="egz13-", dir="."))
print("artifact directory:", work, flush=True)

V = range(81)
digits = [tuple(x // 3**j % 3 for j in range(4)) for x in V]
def enc(v):
    return sum((c % 3) * 3**j for j, c in enumerate(v))
add = [[enc([a+b for a,b in zip(u,v)]) for v in digits] for u in digits]
neg = [enc([-a for a in u]) for u in digits]
third = [[neg[add[a][b]] for b in V] for a in V]
ID = bytes(range(256))
def perm(f):
    return bytes(enc(f(*v)) for v in digits) + ID[81:]
def mul(p,q):  # first p, then q
    return p if q is ID else q if p is ID else p.translate(q)
def inv(p):
    return ID if p is ID else bytes.maketrans(p,ID)
G = [perm(f) for f in (
    lambda a,b,c,d:(a+1,b,c,d), lambda a,b,c,d:(b,c,d,a),
    lambda a,b,c,d:(b,a,c,d), lambda a,b,c,d:(-a,b,c,d),
    lambda a,b,c,d:(a+b,b,c,d))]
def reduce_gens(gs):
    gs = sorted(set(gs)-{ID})
    if len(gs) <= 14:
        return gs
    from sympy.combinatorics import Permutation, PermutationGroup
    out, ps, group = [], [], None
    for g in gs:
        p = Permutation(list(g[:81]))
        if group is None or not group.contains(p):
            out.append(g)
            ps.append(p)
            group = PermutationGroup(ps)
    return out

# A flag is a cap with a distinguished new point. First classify flags
# under the parent's stabilizer; then fuse flags by changing the mark.
atlas = [[()]]
stabs = [G]
levels = []
for n in range(15):
    parents = atlas[-1]
    rows, flags = [], []
    for i,C in enumerate(parents):
        blocked = set(C) | {third[a][b] for a,b in combinations(C,2)}
        row = [None]*81
        for x in V:
            if x in blocked or row[x] is not None:
                continue
            f = len(flags)
            flags.append((i,x))
            row[x] = (f,ID)
            todo = deque([(x,ID)])
            while todo:
                z,p = todo.popleft()
                for g in stabs[i]:
                    w = g[z]
                    if row[w] is None:
                        h = mul(p,g)
                        row[w] = (f,inv(h))
                        todo.append((w,h))
        rows.append(row)
    fused = [None]*len(flags)
    children, newstabs = [], []
    for f,(i,x) in enumerate(flags):
        if fused[f] is not None:
            continue
        C = tuple(sorted(parents[i]+(x,)))
        k = len(children)
        children.append(C)
        fused[f] = (k,ID)
        autos = set()
        for z,ent in enumerate(rows[i]):
            if ent is None or ent[0] != f:
                continue
            back = inv(ent[1])
            for g in stabs[i]:
                autos.add(mul(mul(back,g),rows[i][g[z]][1]))
        for y in C:
            p, j, depth = ID, 0, 0
            for z in C:
                if z == y:
                    continue
                j,h = levels[depth][j][p[z]]
                p = mul(p,h)
                depth += 1
            other,h = rows[j][p[y]]
            t = mul(p,h)
            if other == f:
                autos.add(t)
            if fused[other] is None:
                fused[other] = (k,inv(t))
            else:
                assert fused[other][0] == k
        newstabs.append(reduce_gens(autos))
    assert all(v is not None for v in fused)
    for row in rows:
        for x,ent in enumerate(row):
            if ent is not None:
                j,h = fused[ent[0]]
                row[x] = (j,mul(ent[1],h))
    levels.append(rows)
    atlas.append(children)
    stabs = newstabs
    print("cap size / affine orbits:", n+1, len(children), flush=True)
assert len(atlas[14]) == 2489, "independent census disagrees with supplied size-14 check"
(work/"caps.json").write_text(json.dumps(atlas))
del levels, rows, stabs

FULL = (1<<81)-1
repeat = sum(1<<(81*j) for j in range(14))
ops = []
for v in digits:
    op = []
    for j,t in enumerate(v):
        if t:
            s = 3**j
            left = sum(1<<x for x in V if digits[x][j]+t < 3)
            op.append((left*repeat,t*s,(FULL^left)*repeat,(3-t)*s))
    ops.append(tuple(op))
def shift(bits,x):
    for lo,a,hi,b in ops[x]:
        bits = ((bits&lo)<<a) | ((bits&hi)>>b)
    return bits
def push(dp,x):
    return dp | (shift(dp,x)<<81)
lists = [(2,2,3),(2,2,2,2),(2,3,3),(2,2,2,3),(3,3,3)]
msets = []
for L in lists:
    masses = {0}
    for u in L:
        masses |= {m+u for m in masses}
    msets.append(masses-{0})

def assignment(L,H):
    L = sorted(L,key=lambda u:(H[u].bit_count(),u))
    masses = [0]
    bydepth = []
    for u in L:
        bydepth.append(tuple(u+m for m in masses))
        masses += [u+m for m in masses]
    cache = {}
    def go(t,sums,chosen):
        dom = FULL
        for m,s in zip(bydepth[t],sums):
            if not s:
                dom &= H[m]
            else:
                key = (m,s)
                v = cache.get(key)
                if v is None:
                    v = cache[key] = shift(H[m],neg[s])
                dom &= v
            if not dom:
                return None
        if t and L[t] == L[t-1]:
            dom &= ~((1<<chosen[-1])-1)
        if t+1 == len(L):
            if dom:
                return chosen+[(dom&-dom).bit_length()-1]
            return None
        while dom:
            bit = dom&-dom
            dom ^= bit
            y = bit.bit_length()-1
            out = go(t+1,sums+[add[s][y] for s in sums],chosen+[y])
            if out is not None:
                return out
        return None
    sol = go(0,[0],[])
    if sol is not None:
        for mask in range(1,1<<len(L)):
            m,s = 0,0
            for i,(u,y) in enumerate(zip(L,sol)):
                if mask>>i&1:
                    m += u
                    s = add[s][y]
            assert H[m]>>s&1
        return list(zip(L,sol))

survivors = []
stats = Counter()
perlist = [Counter() for _ in lists]
for n in range(7,14):
    local = Counter()
    for ci,C in enumerate(atlas[n]):
        base,ts = 1,0
        for x in C:
            base = push(base,x)
            ts = add[ts][x]
        for D in combinations(C,13-n):
            local["profiles"] += 1
            tau = ts
            for x in D:
                tau = add[tau][x]
            if tau in C:
                continue
            local["miss"] += 1
            dp = base
            for x in D:
                dp = push(dp,x)
            layer = [(dp>>(81*j)) & FULL for j in range(14)]
            assert not (layer[12]&1 or layer[3]&1)
            H = {m:FULL ^ (layer[12-m] | (layer[3-m] if m<=3 else 0))
                 for m in range(2,11)}
            good = []
            for i,L in enumerate(lists):
                if any(H[m]==0 for m in msets[i]):
                    status = "full"
                else:
                    sol = assignment(L,H)
                    status = "unsat" if sol is None else "sat"
                    if sol is not None:
                        good.append((i,sol))
                local[status] += 1
                perlist[i][status] += 1
            if good:
                survivors.append((n,ci,D,good))
                local["surviving_profiles"] += 1
    stats.update(local)
    print("support",n,dict(local),"elapsed",round(monotonic()-start,1),flush=True)
    (work/"survivors.json").write_text(json.dumps(survivors))
print("total",dict(stats))
print("per list",[(L,dict(s)) for L,s in zip(lists,perlist)])
print("first survivors (support, doubled, feasible assignments):",
      [(atlas[n][ci],D,good) for n,ci,D,good in survivors[:3]])
```
