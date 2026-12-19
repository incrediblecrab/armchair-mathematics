```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Resolve the HS mass deficit by distinguishing cyclic subgroups of
# order 8 inside the centralizer of their unique involution.
N, n = 44352000, 100
I = np.arange(n, dtype=np.uint8)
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
M = PermutationGroup([Permutation(p) for p in gs])
_,sg = M.schreier_sims_incremental(base=[23,22])
loc = {w:23+i for i,w in enumerate(hexads)}
small = [s.array_form for s in sg if s(23)==23 and s(22)==22]
small = [[0]+[1+p[i] for i in range(22)]+[loc[maskmap(p,w)] for w in hexads] for p in small]
K = PermutationGroup([Permutation(p) for p in small])
assert M.order()==244823040 and K.order()==443520

A = np.zeros((n,n),np.uint8)
A[0,1:23] = A[1:23,0] = 1
for i,w in enumerate(hexads,23):
    for j in range(22):
        A[1+j,i] = A[i,1+j] = (w >> j) & 1
    A[i,23:] = [not (w & v) for v in hexads]
assert np.all(A.sum(axis=1)==22)
assert np.array_equal(A@A,16*np.eye(n)+6-6*A.astype(int))

def transport(c,d):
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
        p = transport(u,w)
        if p is not None:
            return p
    return None

t = transport(I==0,I==1)
assert t is not None
ti = np.argsort(t)
G = PermutationGroup(K.generators+[Permutation(t[np.asarray(p)[ti]].tolist()) for p in small])
assert G.order()==N and G.is_transitive()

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
    ps,z = [I],g
    while not np.array_equal(z,I):
        ps.append(z)
        z = g[z]
    return np.stack(ps)

def coarse(P):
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
    levels = chain([v for C in cycles for v in C][:8])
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

rng = np.random.default_rng(224)
stages = chain()
base = [b for b,_ in stages]
P = np.tile(I,(3072,1))
for _,ts in stages:
    P = np.take_along_axis(P,ts[rng.integers(len(ts),size=len(P))],axis=1)
for k in range(0,200,2):
    ag = [Permutation(p.tolist()) for p in P[k:k+2]]
    if PermutationGroup(ag).order()==N:
        sg = P[k:k+2].copy()
        print("HS degree-100 generator images (hex, zero based):",
              [p.tobytes().hex() for p in sg],flush=True)
        break
else:
    raise AssertionError("no generating pair")
initial = {}
for k,g in zip(coarse(P),P):
    initial.setdefault(k,g.copy())
more = np.concatenate([powers(g) for g in initial.values()])
for k,g in zip(coarse(more),more):
    initial.setdefault(k,g.copy())

transversal,rootmaps,centralizers = {},[],{}
for k,t in sorted(initial.items()):
    if len(k)!=2:
        continue
    cs = normalizer_elements(t,powers(t))
    centralizers[t.tobytes()] = cs
    rootid = len(rootmaps)
    # Store u with t' = u t u^-1. A base uniquely identifies t'.
    queue = [(t,I)]
    transversal[t[base].tobytes()] = (rootid,I)
    for v,u in queue:
        for s,si in zip(sg,np.argsort(sg,axis=1)):
            a = s[v[si]]
            key = a[base].tobytes()
            if key not in transversal:
                w = s[u]
                transversal[key] = (rootid,w)
                queue.append((a,w))
    assert len(queue)*len(cs)==N
    csinv = np.argsort(cs,axis=1)
    square = np.take_along_axis(cs,cs,axis=1)
    fourth = np.take_along_axis(square,square,axis=1)
    candidates = cs[np.all(fourth==t,axis=1)]
    mapping = {}
    nextclass = 0
    for g in candidates:
        if g[base].tobytes() in mapping:
            continue
        ps = powers(g)
        assert len(ps)==8
        for v in ps[1::2]:
            conj = np.take_along_axis(cs,v[csinv[:,base]],axis=1)
            for a in conj:
                key = a.tobytes()
                assert mapping.setdefault(key,nextclass)==nextclass
        nextclass += 1
    assert len(mapping)==len(candidates)
    rootmaps.append(mapping)
    print("Involution orbit",len(queue),"centralizer",len(cs),
          "order-8 cyclic classes above this root",nextclass,flush=True)

def refined(P):
    out = []
    for k,g in zip(coarse(P),P):
        extra = (-1,-1)
        if len(k)==8:
            g2 = g[g]
            t = g2[g2]
            j,u = transversal[t[base].tobytes()]
            a = np.argsort(u).astype(np.uint8)[g[u[base]]]
            extra = (j,rootmaps[j][a.tobytes()])
        out.append((k,extra))
    return out

witness = {}
allw = np.concatenate((P,more))
for k,g in zip(refined(allw),allw):
    witness.setdefault(k,g.copy())
cols,normalsets = [],[]
for key,g in sorted(witness.items(),key=lambda z:(len(z[0][0]),z[0])):
    ps = powers(g)
    d = len(ps)
    if d==1:
        normal,els = N,None
    else:
        els = centralizers.get(g.tobytes())
        if els is None:
            els = normalizer_elements(g,ps)
        normal = len(els)
    assert normal%d==0 and N%normal==0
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
assert total==N

u,v = np.triu_indices(n,1)
rows = []
for H,selection in [("edge",A[u,v]==1),("nonedge",A[u,v]==0)]:
    x,y = u[selection],v[selection]
    m = [int(np.count_nonzero(((g[x]==x)&(g[y]==y)) | ((g[x]==y)&(g[y]==x))))
         for _,g,_,_,_ in cols]
    rows.append((H,len(x),m))
rows.append(("M22 vertex",100,[int(np.count_nonzero(g==I)) for _,g,_,_,_ in cols]))

# Enumerate the unordered partitions into two Hoffman-Singleton subgraphs.
# Normalize the half containing vertex 0; its seven neighbors form a
# heptad. Construct both heptad classes from Golay octads, then check
# adjacency and actual HS orbits rather than presupposing transitivity.
heptads = {w & ((1<<22)-1) for w in octads if (w & special).bit_count()==1}
cuts = set()
full = (1<<n)-1
for w in heptads:
    r = 1 | (w<<1)
    for j,B in enumerate(hexads):
        a = (w&B).bit_count()
        assert a in (1,3)
        if a==1:
            r |= 1<<(23+j)
    S = [i for i in range(n) if (r>>i)&1]
    assert len(S)==50 and np.all(A[np.ix_(S,S)].sum(axis=1)==7)
    cuts.add(r)
def pushcut(g,r):
    a = maskmap(g,r)
    return a if a&1 else full^a
unused = set(cuts)
while unused:
    first = min(unused)
    unused.remove(first)
    orbit = [first]
    for r in orbit:
        for s in sg:
            z = pushcut(s,r)
            assert z in cuts
            if z in unused:
                unused.remove(z)
                orbit.append(z)
    marks = [sum(pushcut(g,r)==r for r in orbit) for _,g,_,_,_ in cols]
    rows.append((f"Hoffman-Singleton partition seed {first:x}",len(orbit),marks))

colnum = {t[0]:i for i,t in enumerate(cols)}
for c,els in enumerate(normalsets):
    if els is None:
        continue
    local = Counter(colnum[k] for k in refined(els))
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
    if delta==min(r[0] for r in results) or 325*D<=89*N:
        print(" omitted (column,order,mass)",omitted)
print("Smallest gap in these HS rows",min(r[0] for r in results)-Fraction(89,325),
      "; maximal-subgroup exhaustion not assumed.",flush=True)
```
