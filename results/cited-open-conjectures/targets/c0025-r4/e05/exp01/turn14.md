```python
from collections import Counter
from fractions import Fraction
from math import gcd, lcm, prod
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Reconstruct HS from the Witt design S(3,6,22). Its graph has vertices
# infinity, 22 points, and 77 hexads. No TomLib or character data are used.
N, n = 44352000, 100
bound = Fraction(89,325)
code = [0]
for j in range(12):
    w = sum(1 << (i+j) for i in (0,1,5,6,7,9,11))
    w |= (w.bit_count() & 1) << 23
    code += [a ^ w for a in code]
octads = {a for a in code if a.bit_count() == 8}
special = 3 << 22
hexads = sorted(w ^ special for w in octads if w & special == special)
assert len(hexads) == 77
def maskmap(p,w):
    r = 0
    while w:
        b = w & -w
        r |= 1 << int(p[b.bit_length()-1])
        w ^= b
    return r
O = min(octads)
outside = [i for i in range(24) if not (O >> i) & 1]
def signatures(x):
    return {tuple(sorted(w & O for w in octads if (w >> x) & (w >> y) & 1
                         and (w & O).bit_count() == 4)): y for y in outside if y != x}
x,y = outside[:2]
sx,sy = signatures(x),signatures(y)
assert sx.keys() == sy.keys() and len(sx) == 15
extra = list(range(24))
extra[x] = y
for k,z in sx.items():
    extra[z] = sy[k]
gs = [[(i+1)%23 for i in range(23)]+[23],
      [23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0],extra]
assert all({maskmap(p,w) for w in octads} == octads for p in gs)
M = PermutationGroup([Permutation(p) for p in gs])
base,sg = M.schreier_sims_incremental(base=[23,22])
assert M.order() == 244823040
small = [s.array_form for s in sg if s(23) == 23 and s(22) == 22]
loc = {w:23+i for i,w in enumerate(hexads)}
small = [[0]+[1+p[i] for i in range(22)]+[loc[maskmap(p,w)] for w in hexads] for p in small]
K = PermutationGroup([Permutation(p) for p in small])
assert K.order() == 443520

A = np.zeros((n,n),np.uint8)
A[0,1:23] = A[1:23,0] = 1
for i,w in enumerate(hexads,23):
    for j in range(22):
        A[1+j,i] = A[i,1+j] = (w >> j) & 1
    A[i,23:] = [not (w & v) for v in hexads]
assert np.all(A.sum(axis=1) == 22)
assert np.array_equal(A@A,16*np.eye(n)+6-6*A.astype(int))

def transport_vertex(c,d):
    while True:
        k = int(max(c.max(),d.max()))+1
        L = np.column_stack([c]+[A[:,c==j].sum(axis=1) for j in range(k)])
        R = np.column_stack([d]+[A[:,d==j].sum(axis=1) for j in range(k)])
        _,v = np.unique(np.vstack((L,R)),axis=0,return_inverse=True)
        c,d = v.ravel()[:n],v.ravel()[n:]
        sc,sd = np.bincount(c,minlength=v.max()+1),np.bincount(d,minlength=v.max()+1)
        if not np.array_equal(sc,sd):
            return None
        if len(sc)==k:
            break
    if k==n:
        p = np.argsort(d)[c]
        assert np.array_equal(A,A[np.ix_(p,p)])
        return p
    j = min((int(s),j) for j,s in enumerate(sc) if s>1)[1]
    u = c.copy()
    u[np.flatnonzero(c==j)[0]] = k
    for b in np.flatnonzero(d==j):
        w = d.copy()
        w[b] = k
        p = transport_vertex(u,w)
        if p is not None:
            return p
    return None

t = transport_vertex(np.arange(n)==0,np.arange(n)==1)
assert t is not None
ti = np.argsort(t)
G = PermutationGroup(K.generators+[Permutation(t[np.asarray(p)[ti]].tolist()) for p in small])
assert G.order()==N and G.is_transitive()
I = np.arange(n,dtype=np.uint8)

def chain(preferred=()):
    bs,sg = G.schreier_sims_incremental(base=list(preferred))
    ss = [np.array(s.array_form,np.uint8) for s in sg]
    stages = []
    for b in bs:
        ts,seen = [I],{b}
        for u in ts:
            for s in ss:
                a = int(s[u[b]])
                if a not in seen:
                    seen.add(a)
                    ts.append(s[u])
        stages.append((b,np.stack(ts)))
        ss = [s for s in ss if s[b]==b]
    assert prod(len(ts) for _,ts in stages)==N
    return stages

def powers(g):
    ps = [I]
    v = g
    while not np.array_equal(v,I):
        ps.append(v)
        v = g[v]
    return np.stack(ps)

# Trace invariants of all powers on vertices and on ordered adjacent
# pairs. Canonicalizing under unit powers gives a cyclic-class invariant.
# It will only be used as a class identifier if its representatives'
# independently measured normalizers certify that their masses sum to N.
def fingerprints(P):
    m = len(P)
    active = np.arange(m)
    cur = np.tile(I,(m,1))
    steps = []
    result = [None]*m
    j = 0
    while len(active):
        j += 1
        cur = np.take_along_axis(P[active],cur,axis=1)
        fixed = np.count_nonzero(cur==I,axis=1)
        edges = A[I,cur].sum(axis=1)
        row = np.zeros(m,np.int32)
        row[active] = fixed*128 + edges.astype(np.int32)
        steps.append(row)
        done = active[fixed==n]
        if len(done):
            data = np.stack(steps,axis=1)[done]
            unique,iv = np.unique(data,axis=0,return_inverse=True)
            codes = []
            for v in unique:
                seq = tuple([int(v[-1])]+list(map(int,v[:-1])))
                codes.append(min(tuple(seq[(k*b)%j] for b in range(j))
                                 for k in range(1,j+1) if gcd(k,j)==1))
            for z,k in zip(done,iv.ravel()):
                result[z] = codes[k]
        keep = fixed!=n
        active,cur = active[keep],cur[keep]
        assert j<=100
    return result

rng = np.random.default_rng(224)
P = np.tile(I,(3072,1))
for _,ts in chain():
    P = np.take_along_axis(P,ts[rng.integers(len(ts),size=len(P))],axis=1)
witness = {}
for k,g in zip(fingerprints(P),P):
    witness.setdefault(k,g.copy())
more = np.concatenate([powers(g) for g in witness.values()])
for k,g in zip(fingerprints(more),more):
    witness.setdefault(k,g.copy())
print("HS order",N,"distinct witnessed cyclic invariants",len(witness),flush=True)

def normalizer_elements(g,ps):
    d = len(ps)
    cycles,seen = [],set()
    for b in range(n):
        if b not in seen:
            C = []
            while b not in seen:
                C.append(b)
                seen.add(b)
                b = int(g[b])
            cycles.append(C)
    cycles.sort(key=lambda c:-len(c))
    lens = np.zeros(n,np.uint8)
    for C in cycles:
        lens[C] = len(C)
    preferred = [v for C in cycles for v in C][:8]
    levels = chain(preferred)
    ans = []
    for k in range(1,d):
        if gcd(k,d)!=1:
            continue
        target = ps[k]
        arr = I.reshape(1,n)
        assigned = {}
        for b,ts in levels:
            if not len(arr):
                break
            block = max(1,40000//len(ts))
            survivors = []
            for beg in range(0,len(arr),block):
                z = arr[beg:beg+block][:,ts].reshape(-1,n)
                ok = lens[z[:,b]] == lens[b]
                if b in assigned:
                    root,s = assigned[b]
                    ok &= z[:,b] == ps[(s*k)%d,z[:,root]]
                if np.any(ok):
                    survivors.append(z[ok])
            arr = np.concatenate(survivors) if survivors else np.empty((0,n),np.uint8)
            if b not in assigned:
                v,s = b,0
                while v not in assigned:
                    assigned[v] = (b,s)
                    s += 1
                    v = int(g[v])
        if len(arr):
            good = np.all(arr[:,g] == target[arr],axis=1)
            if np.any(good):
                ans.append(arr[good])
    return np.concatenate(ans)

cols,normalsets = [],[]
for key,g in sorted(witness.items(),key=lambda z:(len(z[0]),z[0])):
    ps = powers(g)
    d = len(ps)
    if d == 1:
        normal,els = N,None
    else:
        els = normalizer_elements(g,ps)
        normal = len(els)
    assert normal % d == 0 and N % normal == 0
    phi = sum(gcd(k,d)==1 for k in range(d))
    diag = normal//d
    mass,rem = divmod(N*phi,d*diag)
    assert not rem
    cols.append((key,g,d,diag,mass))
    normalsets.append(els)
total = sum(t[-1] for t in cols)
print("HS (column,order,diagonal mark,mass)",
      [(c,d,m,w) for c,(_,_,d,m,w) in enumerate(cols)],flush=True)
print("Unrestricted generator mass",total,"deficit",N-total,flush=True)
assert total==N, "Fingerprint refinement needed; no claim of complete columns."

# The edge and nonedge rows use the full unordered pairs, so a coset
# may be fixed even when its two endpoints are interchanged.
u,v = np.triu_indices(n,1)
rows = []
for H,selection in [("edge",A[u,v]==1),("nonedge",A[u,v]==0)]:
    x,y = u[selection],v[selection]
    m = [int(np.count_nonzero(((g[x]==x)&(g[y]==y)) | ((g[x]==y)&(g[y]==x))))
         for _,g,_,_,_ in cols]
    rows.append((H,len(x),m))
rows.append(("M22 vertex",100,[int(np.count_nonzero(g==I)) for _,g,_,_,_ in cols]))
colnum = {t[0]:i for i,t in enumerate(cols)}
for c,els in enumerate(normalsets):
    if els is None:
        continue
    local = Counter(colnum[k] for k in fingerprints(els))
    h,ix = len(els),N//len(els)
    marks = []
    for j,(_,_,_,_,w) in enumerate(cols):
        f,rem = divmod(ix*local[j],w)
        assert not rem
        marks.append(f)
    rows.append((f"N(cyclic column {c} of order {cols[c][2]})",ix,marks))

results = []
for H,ix,m in rows:
    assert m[0]==ix and sum(a*t[-1] for a,t in zip(m,cols))==N
    omitted = tuple((c,d,w) for c,((_,_,d,_,w),f) in enumerate(zip(cols,m)) if not f)
    D = sum(t[-1] for t in omitted)
    results.append((Fraction(D,N),ix,H,D,omitted))
for delta,ix,H,D,omitted in sorted(results):
    print(H,"index",ix,"D",D,"delta",delta,"margin",325*D-89*N)
    if delta==min(r[0] for r in results) or delta<=bound:
        print(" omitted (column,order,mass)",omitted)
print("Smallest gap in these HS rows",min(r[0] for r in results)-bound,
      "; maximal-subgroup exhaustion not assumed.",flush=True)
```
