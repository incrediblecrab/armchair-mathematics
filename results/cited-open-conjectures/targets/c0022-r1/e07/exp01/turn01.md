```python
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import chain
from time import monotonic
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

start = monotonic()
P = (1 << 11) | (1 << 9) | (1 << 7) | (1 << 6) | (1 << 5) | 3
C, x = [], 1
for j in range(23):
    C.append(2048 | x)
    x <<= 1
    if x & 2048:
        x ^= P
assert x == 1
C.append(2048)  # coordinate 23 is infinity
E = tuple(range(24))

def basis(vectors):
    rows = {}
    for z in vectors:
        while z:
            p = z.bit_length() - 1
            if p not in rows:
                rows[p] = z
                break
            z ^= rows[p]
    return rows

def quotient(z, rows):
    for p in sorted(rows, reverse=True):
        if z & (1 << p):
            z ^= rows[p]
    return z

def coordinates(vectors):
    rows, steps = {}, []
    for z in vectors:
        a = 0
        while z:
            p = z.bit_length() - 1
            if p not in rows:
                rows[p] = (z, 1 << len(rows))
            v, b = rows[p]
            z ^= v
            a ^= b
        steps.append(a)
    return np.array(steps, dtype=np.int32), len(rows)

def distances(s, r):
    layer = np.full(1 << r, -1, dtype=np.int8)
    layer[0] = 0
    front = np.array([0], dtype=np.int32)
    d = 0
    while len(front):
        nbr = (front[:, None] ^ s).ravel()
        nbr = nbr[layer[nbr] == -1]
        if not len(nbr):
            break
        d += 1
        layer[nbr] = d
        front = np.flatnonzero(layer == d).astype(np.int32)
    assert np.min(layer) == 0
    return layer, d

def examine(S, lift):
    if not S:
        return "singleton", None
    s, r = coordinates([z | (4096 if lift else 0) for z in S])
    k = len(s)
    layer, d = distances(s, r)
    vertices = np.arange(1 << r, dtype=np.int32)
    inward = np.zeros(1 << r, dtype=np.int16)
    outward = inward.copy()
    for z in s:
        adj = layer[vertices ^ z]
        inward += adj < layer
        outward += adj > layer
    c, b = [], []
    for i in range(d + 1):
        sel = layer == i
        ci, bi = inward[sel], outward[sel]
        if ci.min() != ci.max() or bi.min() != bi.max():
            return "not_DR", None
        c.append(int(ci[0]))
        b.append(int(bi[0]))
    if d < 5:
        return "DR_d<5", None

    # Walsh transform of the indicator of the distinct steps, on their span.
    w = np.zeros(1 << r, dtype=np.int32)
    w[s] = 1
    for j in range(r):
        halves = w.reshape(-1, 2, 1 << j)
        a, t = halves[:, 0].copy(), halves[:, 1].copy()
        halves[:, 0], halves[:, 1] = a + t, a - t
    theta = int(w[1:].max())
    assert w[0] == k and theta < k and len(np.unique(w)) == d + 1

    u = [Q(1)]
    for i in range(d):
        ai = k - c[i] - b[i]
        u.append(((theta - ai) * u[i] - (c[i] * u[i-1] if i else 0)) / b[i])
    assert theta*u[d] == c[d]*u[d-1] + (k-c[d])*u[d]
    R = tuple(i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1, d+1))
    delta = lambda i, j: i*i*(1-u[j]) - j*j*(1-u[i])
    pairs = tuple((i, delta(i,d-1), delta(i,d)) for i in range(d//2+1,d-1))
    return "DR_d>=5", (tuple(b[:-1]), tuple(c[1:]), theta, tuple(u), R, pairs)

def minor(T, D):
    rows = basis(C[j] for j in T)
    omit = set(T) | set(D)
    return sorted({quotient(z, rows) for j,z in enumerate(C) if j not in omit} - {0})

for T, expected in [((23,), (23,9)), ((23,0), (22,10))]:
    status, obj = examine(minor(T, ()), True)
    assert status == "DR_d>=5" and (obj[0][0],obj[2]) == expected
    print("CONTROL T,D,lift =", T, (), 1, "b,c,theta,u,R,(i,D1,D2) =", obj, flush=True)

# Construct generators in these coordinates, verifying the linear action.
# In addition to PSL(2,23), find a nonidentity Golay automorphism fixing five points.
metric, _ = distances(np.array(C,dtype=np.int32),12)
levels = [np.array([0],dtype=np.int32)]
base = []
for m in range(12):
    sums = levels[-1]
    if m < 5:
        j = m
    else:
        def key(j):
            hist = np.bincount(metric[sums ^ C[j]], minlength=5)
            return tuple(map(int,hist[1:]))
        j = max((i for i in E if C[i] not in sums), key=key)
    assert C[j] not in sums
    base.append(j)
    levels.append(np.r_[sums, sums ^ C[j]])
patterns = [metric[levels[m] ^ C[base[m]]] for m in range(12)]
index = {v:j for j,v in enumerate(C)}

def extra(m, image):
    if m == 12:
        lin = np.empty(4096, dtype=np.int32)
        lin[levels[-1]] = image
        g = tuple(index[int(lin[v])] for v in C)
        return g if g != E else None
    for j in sorted(E, key=lambda j: j == base[m]):
        other = image ^ C[j]
        if np.array_equal(metric[other], patterns[m]):
            g = extra(m+1, np.r_[image,other])
            if g is not None:
                return g
    return None

shift = tuple((j+1)%23 for j in range(23)) + (23,)
inv = (23,) + tuple((-pow(j,-1,23))%23 for j in range(1,23)) + (0,)
gens = [shift, inv, extra(5,levels[5])]
for g in gens:
    assert g is not None and sorted(g) == list(E)
    image = np.array([0],dtype=np.int32)
    for j in base:
        image = np.r_[image,image ^ C[g[j]]]
    lin = np.empty(4096,dtype=np.int32)
    lin[levels[-1]] = image
    assert all(lin[v] == C[g[j]] for j,v in enumerate(C))
group = lambda gs: PermutationGroup([Permutation(list(g)) for g in gs])
G = group(gens)
order = int(G.order())
assert order == 244823040
print("M24 verified; third generator =", gens[2], flush=True)

def subset_orbits(n, gs):
    # Two lookup tables apply each coordinate permutation to a whole BFS frontier.
    cut = n//2
    low = (1 << cut)-1
    def table(images):
        a = np.zeros(1 << len(images), dtype=np.uint32)
        for i,j in enumerate(images):
            h = 1 << i
            a[h:2*h] = a[:h] | (1 << j)
        return a
    tabs = [(table(g[:cut]), table(g[cut:])) for g in gs if tuple(g)!=tuple(range(n))]
    seen = np.zeros(1 << n, dtype=bool)
    reps = []
    for offset in range(0, len(seen), 65536):
        for v in offset + np.flatnonzero(~seen[offset:offset+65536]):
            if seen[v]:
                continue
            seen[v] = True
            f = np.array([v],dtype=np.uint32)
            size = 1
            while len(f):
                lo, hi = f & low, f >> cut
                new = []
                for A,B in tabs:
                    w = A[lo] | B[hi]
                    w = w[~seen[w]]
                    if len(w):
                        seen[w] = True
                        size += len(w)
                        new.append(w)
                if not new:
                    break
                f = np.concatenate(new)
            reps.append((int(v),size))
    assert sum(z for _,z in reps) == 1 << n
    return reps

def mul(g,h):
    return tuple(g[i] for i in h)

def transversal(p, gs):
    tr = {p:E}
    todo = deque([p])
    while todo:
        a = todo.popleft()
        for g in gs:
            b = g[a]
            if b not in tr:
                tr[b] = mul(g,tr[a])
                todo.append(b)
    return tr

def set_stab(T, expected):
    if not T:
        return gens
    base2, strong = G.schreier_sims_incremental(base=list(T))
    assert tuple(base2[:len(T)]) == T
    strong = [tuple(g.array_form) for g in strong]
    trans = []
    for p in T:
        trans.append(transversal(p,strong))
        strong = [g for g in strong if g[p] == p]
    chosen = [g for g in strong if g != E]
    allowed = set(T)
    def extend(j,h):
        if j == len(T):
            return h
        for r,t in trans[j].items():
            if h[r] in allowed:
                z = extend(j+1,mul(h,t))
                if z is not None:
                    return z
        return None
    for j in reversed(range(len(T))):
        p = T[j]
        reachable = transversal(p,chosen)
        for q in T[j+1:]:
            if q in reachable or q not in trans[j]:
                continue
            h = extend(j+1,trans[j][q])
            if h is not None:
                chosen.append(h)
                reachable = transversal(p,chosen)
    assert all({g[i] for i in T} == allowed for g in chosen)
    # Compress the generating list and certify its order by orbit-stabilizer.
    small, H = [], None
    for g in sorted(set(chosen),key=lambda g: sum(i!=v for i,v in enumerate(g)),reverse=True):
        if H is None or not H.contains(Permutation(list(g))):
            small.append(g)
            H = group(small)
            if int(H.order()) == expected:
                break
    assert (int(H.order()) if H else 1) == expected
    return small

def bits(mask, names):
    return tuple(j for l,j in enumerate(names) if mask & (1 << l))

all_subsets = subset_orbits(24,gens)
assert all(order % size == 0 for _,size in all_subsets)
Ts = []
for m,size in all_subsets:
    if m.bit_count() <= 8:
        T = bits(m,E)
        if len(basis(C[j] for j in T)) == len(T):
            Ts.append((T,size))
Ts.sort(key=lambda t:(len(t[0]),t[0]))
print("subset orbits =",len(all_subsets),"independent T orbits by rank =",
      sorted(Counter(len(T) for T,_ in Ts).items()),flush=True)

totals, sign_counts, endpoints = Counter(), Counter(), Counter()
arrays = {}
best = None
pair_orbits = 0
for T, ts in Ts:
    rest = tuple(j for j in E if j not in T)
    H = set_stab(T,order//ts)
    if T:
        gs = [tuple(rest.index(g[j]) for j in rest) for g in H]
        Ds = subset_orbits(len(rest),gs)
    else:
        Ds = all_subsets
    assert all((order//ts) % ds == 0 for _,ds in Ds)
    pair_orbits += len(Ds)
    local = Counter()
    for mask,ds in Ds:
        D = bits(mask,rest)
        S = minor(T,D)
        for lift in (False,True):
            status, obj = examine(S,lift)
            totals[status] += 1
            local[status] += 1
            if obj is None:
                continue
            b,c,theta,u,R,pairs = obj
            key = b,c
            if key not in arrays:
                arrays[key] = [0,(T,D,int(lift)),theta,R,pairs]
            arrays[key][0] += 1
            endpoints[(R[-2]>R[-1])-(R[-2]<R[-1])] += 1
            for i,A,B in pairs:
                sign_counts[((A>0)-(A<0),(B>0)-(B<0))] += 1
                if best is None or min(A,B)>best[0]:
                    best = (min(A,B),T,D,int(lift),b,c,theta,i,A,B)
                if A>0 and B>0:
                    print("COUNTEREXAMPLE T,D,lift",T,D,int(lift),"certificate",obj,flush=True)
    print("T =",T,"orbit size =",ts,"D orbits =",len(Ds),"graphs =",dict(local),
          "elapsed seconds =",int(monotonic()-start),flush=True)

# Higher contraction rank leaves ambient dimension <=3, <=4 after doubling.
# A dependent T is equivalent to its basis: its other columns project to zero.
print("TOTAL pair orbits",pair_orbits,"graphs",dict(totals),"distinct eligible arrays",len(arrays))
print("sign pairs across eligible indices",dict(sign_counts),
      "sign(R[d-1]-R[d])",dict(endpoints),"closest simultaneous comparison",best)
for (b,c),(n,example,theta,R,pairs) in sorted(arrays.items(),key=lambda z:(len(z[0][0]),z[0][0])):
    print("ARRAY",b,c,"count",n,"first T,D,lift",example,"theta",theta,
          "eligible scores",','.join(map(str,R)),
          "interior D pairs",';'.join(f'{i}:{a},{v}' for i,a,v in pairs))
```
