```python
from math import comb
from functools import lru_cache
from collections import Counter
import time, zlib, base64
import numpy as np

start = time.monotonic()
s = 11
L = lambda a, k: sum(comb(a, j) for j in range(k + 1))

def products(p, q):
    return [2 * L(p + 2*i, i) * L(q + 10 - 2*i, 5-i) for i in range(6)]

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def pack(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def gate(p, q, i, j):
    r = p+j
    m = p+2*i+int(j >= 6)
    T = p+i+max(0, j-5)
    t = min(m, r, T-1)
    if t < 0 or r-t > p+s+q-m:
        return None
    return (1 << t)-1 | (((1 << (r-t))-1) << m)

def typ(x, p):
    return (p-(x & ((1 << p)-1)).bit_count(),
            (x >> p) & 2047, (x >> (p+s)).bit_count())

def check_gates(p, q):
    n = p+s+q
    a = np.arange(1 << n, dtype=np.int32)
    pc = np.fromiter((x.bit_count() for x in range(1 << n)), np.int16)
    masks = [(1 << k)-1 for k in range(n+1)]
    sizes, checked = [], 0
    for i in range(6):
        m = p+2*i
        inside = (pc[a & masks[m]] >= p+i) & (pc[a >> (m+1)] <= 5-i)
        sizes.append(int(inside.sum()))
        for j in range(12):
            r = p+j
            k = m+int(j >= 6)
            outsiders = a[(pc == r) & ~inside]
            one_test = a[(pc == r) & (pc[a & masks[k]] < p+i+max(0, j-5))]
            assert np.array_equal(outsiders, one_test)
            g = gate(p, q, i, j)
            if not len(outsiders):
                assert g is None
                continue
            assert g is not None and not inside[g] and pc[g] == r
            assert typ(g, p) == typ(gate(5, 5, i, j), 5)
            assert all(pc[outsiders & msk].max() == pc[g & msk] for msk in masks)
            checked += len(outsiders)
    assert sizes == products(p, q)
    print("direct check", (n,p,q), "products", sizes,
          "ranked outsider occurrences checked", checked, flush=True)

cases = [(2,2), (2,3), (3,3)]
for p, q in cases:
    check_gates(p, q)

prefix = np.array([[(w & ((1 << k)-1)).bit_count() for k in range(12)]
                   for w in range(2048)], dtype=np.int8)
D = np.zeros((2048,2048), np.int8)
for k in range(12):
    v = prefix[:, k]
    np.maximum(D, v[:,None] + v[None,:] - k, out=D)

types = [(u,w,c) for u in range(6) for c in range(6-u) for w in range(2048)
         if D[w,w] >= max(2*u, 2*c+2*w.bit_count()-s)]
U,W,C = np.array(types).T
J = prefix[W,-1]+C-U
assert min(J) == 0 and max(J) == s
E = np.empty((len(J),len(J)), bool)
for t, (u,w,c) in enumerate(types):
    E[t] = D[w,W] < np.maximum(u+U, c+C+w.bit_count()+prefix[W,-1]-s)
assert not E.diagonal().any() and np.array_equal(E, E.T)
deg = E.sum(axis=1)
order = np.array(sorted(range(len(J)), key=lambda t: (
    int(deg[t]), -int(prefix[W[t]].sum()-12*U[t]), types[t])))
conf = [pack(E[t,order]) for t in order]
del E
types = [types[t] for t in order]
U,W,C,J = U[order],W[order],C[order],J[order]
N = len(types)
idx = {v:i for i,v in enumerate(types)}
full = (1 << N)-1
nonanchor = pack(U+C < 5)
isolated = sum(1 << t for t, f in enumerate(conf) if not f)
groups = sorted(set(zip(map(int,U),map(int,C))))
gm = [pack((U == u) & (C == c)) for u,c in groups]
outs, gates = [], []
esc = [0]*N
for i in range(6):
    bad = prefix[W,2*i+(J >= 6).astype(int)]-U < i+np.maximum(0,J-5)
    outs.append([pack(bad & (J == j)) for j in range(12)])
    gates.append([])
    for j in range(12):
        g = gate(5,5,i,j)
        t = -1 if g is None else idx.get(typ(g,5),-1)
        if t >= 0:
            assert outs[i][j] & (1 << t)
        gates[-1].append(t)
    for t in np.flatnonzero(bad):
        esc[t] |= 1 << i

def cliques(x):
    # Deterministic replay: integer vertex IDs index the sorted `types` list.
    while x:
        y = x
        K = 0
        while y:
            b = y & -y
            K |= b
            y &= conf[b.bit_length()-1]
        yield K
        x ^= K

@lru_cache(maxsize=24000)
def cc(x):
    return (x & isolated).bit_count() + sum(1 for _ in cliques(x & ~isolated))

def coefficients(x):
    return tuple(cc(x & group) for group in gm)

def replay_group_charges(x, p, q):
    for (u,c), group in zip(groups,gm):
        charge = comb(p,u)*comb(q,c)
        if charge:
            for K in cliques(x & group):
                yield tuple(bits(K)), charge

def branches(x, need):
    # Within each split branch on the FIRST outsider in increasing rank.
    # Choose the split with the lowest sum of squared child pool sizes.
    best = None
    for i in bits(need):
        z = x
        children = []
        score = 0
        for j,t in enumerate(gates[i]):
            if t >= 0 and z & (1 << t):
                y = z & ~conf[t]
                children.append((i,j,y,need & ~esc[t]))
                score += y.bit_count()**2
            z &= ~outs[i][j]
        key = (score, i)
        if best is None or key < best[0]:
            best = key, children
    return best[1]

def residual_cover(x, weights, emit=None):
    rem = weights.copy()
    cost = 0
    while x:
        y = x
        vv = []
        while y:
            b = y & -y
            t = b.bit_length()-1
            vv.append(t)
            y &= conf[t]
        d = min(rem[t] for t in vv)
        assert d > 0
        cost += d
        if emit is not None:
            emit(tuple(vv), d)
        for t in vv:
            rem[t] -= d
            if rem[t] == 0:
                x ^= 1 << t
    return cost

def certify(x, p, q, M):
    wanted = {types[t] for t in bits(x)}
    n = p+q+s
    a = np.array([v for v in range(1 << n) if typ(v,p) in wanted], np.int32)
    wt = sum(comb(p,u)*comb(q,c) for u,w,c in wanted)
    assert wt == len(a) and wt > M and M == max(products(p,q))
    pc = np.fromiter((v.bit_count() for v in range(1 << n)), np.int16)
    low, high = n, 0
    for i in range(0,len(a),32):
        b = a[i:i+32,None]
        low = min(low, int(pc[b & a].min()))
        high = max(high, int(pc[b | a].max()))
    assert low >= p and high <= n-q
    codes = np.array(sorted((6*u+c)*2048+w for u,w,c in wanted), dtype="<u2")
    print("WIN", (n,p,q), "size", wt, "all ordered pairs", wt*wt,
          "min intersection, max union", low,high,
          "self rank extrema", int(pc[a].min()),int(pc[a].max()),
          "products",products(p,q), "type codes (6*u+c)*2048+w, <u2 zlib b85:",
          base64.b85encode(zlib.compress(codes.tobytes(),9)).decode(), flush=True)
    raise SystemExit

def greedy_witness(x,p,q,M,weights):
    chosen = total = 0
    while x:
        b = x & -x
        t = b.bit_length()-1
        chosen |= b
        total += weights[t]
        x &= ~(b | conf[t])
    if total > M:
        certify(chosen,p,q,M)
    return total

rootcoef = coefficients(nonanchor)
pairs = [(p,q) for p in range(2,179) for q in range(p,357-p)]
def gw(p,q):
    return tuple(comb(p,u)*comb(q,c) for u,c in groups)
def dot(a,b):
    return sum(i*j for i,j in zip(a,b))
wide = {k:(gw(*k),max(products(*k))) for k in pairs}
survivors = [k for k,(w,m) in wide.items() if dot(rootcoef,w)>m]
print("graph", N, "nonanchors",nonanchor.bit_count(),"isolates",isolated.bit_count(),
      "group order",groups,"nonanchor root cover",rootcoef,
      "finite pairs",len(pairs),"root survivors",len(survivors), flush=True)

all_open = {}
def test(p,q,deadline):
    M = max(products(p,q))
    groupweights = gw(p,q)
    weights = [comb(p,u)*comb(q,c) for u,w,c in types]
    levels = sorted(set(weights)-{0})
    layers = []
    prev = 0
    for h in levels:
        layers.append((h-prev, pack(np.array(weights) >= h)))
        prev = h
    root = layers[0][1]  # Includes every realizable top anchor as well.
    todo = [(root,63,())]
    stats = Counter()
    opened = []
    bestgreedy = 0
    while todo and time.monotonic() < deadline:
        x,need,path = todo.pop()
        stats["nodes"] += 1
        if dot(coefficients(x),groupweights) <= M:
            stats["group cover"] += 1
            continue
        ub = sum(d*cc(x & layer) for d,layer in layers)
        if ub <= M:
            stats["layer cover"] += 1
            continue
        if need:
            ch = branches(x,need)
            stats["split nodes"] += 1
            todo.extend((y,h,path+((i,j),)) for i,j,y,h in reversed(ch))
            continue
        ub = min(ub, residual_cover(x,weights))
        if ub <= M:
            stats["residual cover"] += 1
        else:
            bestgreedy = max(bestgreedy,greedy_witness(x,p,q,M,weights))
            opened.append((ub,path,x))
    all_open[p,q] = (opened,todo)
    print("gate search", (s+p+q,p,q), "target", M+1, dict(stats),
          "fully escaped unresolved pools",len(opened),"unvisited nodes",len(todo),
          "largest verified greedy weight in unresolved pools",bestgreedy,
          "largest unresolved (upper bound, split/rank-offset path)",
          [(b,h) for b,h,x in sorted(opened,reverse=True)[:4]], flush=True)

for p,q in cases:
    test(p,q,min(start+265,time.monotonic()+67))

if all(not a and not b for a,b in all_open.values()):
    # Each rectangle here has one fixed p and an interval of q's.
    # A recorded charge vector at the upper corner is valid on the rectangle.
    def runs(keys):
        out = []
        for p,q in sorted(keys):
            if out and out[-1][0] == p and out[-1][2]+1 == q:
                out[-1] = p,out[-1][1],q
            else:
                out.append((p,q,q))
        return out

    def thin(coef,p,l,h,remain,stats):
        if dot(coef,wide[p,h][0]) <= wide[p,l][1]:
            stats["closed rectangles"] += 1
            stats["closed branch-parameter pairs"] += h-l+1
        elif dot(coef,wide[p,l][0]) > wide[p,h][1]:
            remain.append((p,l,h))
        else:
            assert l < h
            m = (l+h)//2
            thin(coef,p,l,m,remain,stats)
            thin(coef,p,m+1,h,remain,stats)

    stack = [(nonanchor,63,(),runs(survivors))]
    remaining = set()
    stats = Counter()
    while stack and time.monotonic() < start+275:
        x,need,path,rects = stack.pop()
        stats["nodes"] += 1
        coef = coefficients(x)
        keep = []
        for p,l,h in rects:
            thin(coef,p,l,h,keep,stats)
        if keep:
            if need:
                stack.extend((y,k,path+((i,j),),keep)
                             for i,j,y,k in reversed(branches(x,need)))
            else:
                remaining.update((p,q) for p,l,h in keep for q in range(l,h+1))
    for _,_,_,rects in stack:
        remaining.update((p,q) for p,l,h in rects for q in range(l,h+1))
    print("shared nonanchor gates",dict(stats),"unvisited nodes",len(stack),
          "unresolved parameters",len(remaining),"first unresolved runs",runs(remaining)[:40])
print("seconds",round(time.monotonic()-start,2),flush=True)
```
