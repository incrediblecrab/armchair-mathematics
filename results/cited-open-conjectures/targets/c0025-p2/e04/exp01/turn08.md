```python
from fractions import Fraction
from itertools import product
from math import gcd
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

# Reconstruct all maximal rows for M22 from the Witt design S(3,6,22).
# First certify that every proper transitive subgroup is impossible;
# then every maximal subgroup must be the stabilizer of a proper subset.
def mul(a,b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return v

def norm(v):
    a = next(i for i in v if i)
    return tuple(mul(mul(a,a),x) for x in v)

pts = sorted({norm(v) for v in product(range(4),repeat=3) if any(v)})
inf = 21
gens = [bytes([pts.index(norm(f(*v))) for v in pts]+[inf])
        for f in (lambda x,y,z:(y,z,x),lambda x,y,z:(x^y,y,z),
                  lambda x,y,z:(mul(2,x),mul(3,y),z))]
lines = [tuple([i for i,(x,y,z) in enumerate(pts)
                if (mul(x,a)^mul(y,b)^mul(z,c))==0]+[inf]) for a,b,c in pts]
oval = tuple(sorted(pts.index(v) for v in
                    [(1,t,mul(t,t)) for t in range(4)]+[(0,1,0),(0,0,1)]))
ovals,seen = [oval],{oval}
for O in ovals:
    for s in gens:
        B = tuple(sorted(s[i] for i in O))
        if B not in seen:
            ovals.append(B)
            seen.add(B)
blocks = lines+ovals
assert len(blocks)==77
inc = np.zeros((22,77),dtype=np.int32)
for j,B in enumerate(blocks):
    inc[list(B),j] = 1
assert all(np.count_nonzero(inc[i]&inc[j]&inc[k])==1
           for i in range(22) for j in range(i) for k in range(j))

# Extend L3(4) by an even design automorphism moving infinity.
ordering = [21]+list(range(21))
def transporter(images, c1, c2):
    k = len(images)
    if k==22:
        p = [0]*22
        for i,j in zip(ordering,images):
            p[i] = j
        if sum(p[i]>p[j] for i in range(22) for j in range(i+1,22))%2==0:
            return bytes(p)
        return None
    a = ordering[k]
    labels, new1 = np.unique(2*c1+inc[a],return_inverse=True)
    target = np.bincount(new1)
    for b in ([0] if not images else range(22)):
        if b in images:
            continue
        other = 2*c2+inc[b]
        new2 = np.searchsorted(labels,other)
        if new2.max()>=len(labels) or not np.array_equal(labels[new2],other):
            continue
        if not np.array_equal(np.bincount(new2,minlength=len(labels)),target):
            continue
        p = transporter(images+[b],new1,new2)
        if p is not None:
            return p
    return None

zero = np.zeros(77,dtype=np.int32)
s = transporter([],zero,zero)
assert s is not None and s[inf]==0
gens.append(s)
ident = bytes(range(22))
elts,seen = [ident],{ident}
tables = [g+bytes(range(22,256)) for g in gens]
for p in elts:
    for tr in tables:
        t = p.translate(tr)
        if t not in seen:
            seen.add(t)
            elts.append(t)
N = len(elts)
assert N==443520
P = np.frombuffer(b''.join(elts),dtype=np.uint8).reshape(N,22)
del elts,seen
whole = np.arange(N,dtype=np.int32)
base,stab = [],whole
while len(stab)>1:
    j = int((P[stab]==np.arange(22)).sum(axis=0).argmin())
    base.append(j)
    stab = stab[P[stab,j]==j]
base = np.array(base)
coeff = 22**np.arange(len(base),dtype=np.int64)
keys = P[:,base]@coeff
if 22**len(base)<=10_000_000:
    lookup = np.full(22**len(base),-1,dtype=np.int32)
    lookup[keys] = whole
    def ids(a):
        return lookup[a@coeff]
else:
    perm = np.argsort(keys).astype(np.int32)
    ordered = keys[perm]
    def ids(a):
        return perm[np.searchsorted(ordered,a@coeff)]

ib = np.argsort(P,axis=1).astype(np.uint8)[:,base].copy()
inv = ids(ib)
def left(s):
    return ids(P[s,P[:,base]])
def right(X,s):
    return ids(P[np.ix_(X,P[s,base])])
def conjugate(X,s):
    return ids(P[X[:,None],P[s,ib[X]]])
def powers(s):
    ans = [0]
    t = s
    while t:
        ans.append(int(t))
        t = ids(P[t,P[s,base]])
    return np.array(ans,dtype=np.int32)
def components(edges):
    n,k = len(edges[0]),len(edges)
    targets = np.column_stack(edges).astype(np.int32,copy=False).ravel()
    graph = csr_matrix((np.ones(n*k,dtype=np.int8),targets,
                        np.arange(0,n*k+1,k,dtype=np.int32)),shape=(n,n))
    return connected_components(graph,directed=False)[1]

genids = [ids(np.frombuffer(g,dtype=np.uint8)[base]) for g in gens]
cl = components([right(left(s),inv[s]) for s in genids])
creps = np.unique(cl,return_index=True)[1]
csize = np.bincount(cl)

# Triangular substitution needs only cyclic rows and columns: an element
# cannot generate a noncyclic subgroup. Compute the normalizers directly.
cyclic = []
covered = set()
rational = np.full(len(creps),-1,dtype=np.int32)
for s in sorted(creps,key=lambda s:len(powers(s))):
    if cl[s] in covered:
        continue
    pw = powers(s)
    k = len(pw)
    prim = pw[[i for i in range(k) if gcd(i,k)==1]]
    ordinary = np.unique(cl[prim])
    rational[ordinary] = len(cyclic)
    covered.update(ordinary.tolist())
    normorder = int(np.isin(conjugate(whole,s),prim).sum())
    cyclic.append((s,pw,k,len(prim),normorder))
assert min(rational)>=0
rc = rational[cl]
x = []
for i,(s,pw,k,phi,normorder) in enumerate(cyclic):
    counts = np.bincount(rc[pw],minlength=len(cyclic))
    row = []
    for j,(_,_,_,ph,normj) in enumerate(cyclic[:i+1]):
        m,r = divmod(int(counts[j])*normj,k*ph)
        assert not r
        row.append(m)
    w,r = divmod(N-sum(m*z for m,z in zip(row,x)),row[-1])
    assert not r and w==N//normorder*phi
    x.append(w)
assert sum(x)==N and x==np.bincount(rc).tolist()

# A transitive subgroup of degree 22 contains a Sylow 11 of M22.
# Its generator has two 11-orbits. For one fixed C11, prove that
# adjoining *any* element mixing the two orbits generates all of M22.
s,pw,_,_,normorder = next(t for t in cyclic if t[2]==11)
assert N%121 and np.count_nonzero(P[s]==np.arange(22))==0
bits = 1<<np.arange(22,dtype=np.int32)
subset = sorted(set(P[pw,0].tolist()))
assert len(subset)==11
def image(sub):
    a = np.zeros(N,dtype=np.int32)
    for j in sub:
        a |= bits[P[:,j]]
    return a
preserves = image(subset)==sum(1<<j for j in subset)
cc = components([left(s)])
reps = np.unique(cc,return_index=True)[1]
dc = components([cc[right(reps,s)]])
dc_of = dc[cc]
dc_reps = np.unique(dc_of,return_index=True)[1]
nr = reps[np.isin(conjugate(reps,s),pw)]
assert len(nr)*11==normorder
done = np.zeros(len(dc_reps),dtype=bool)
done[dc_of[preserves]] = True
checks = 0
for t in dc_reps:
    if done[dc_of[t]]:
        continue
    ct = conjugate(nr,t)
    done[dc_of[ct]] = True
    done[dc_of[inv[ct]]] = True
    step = dc[cc[right(reps,t)]]
    reached = np.zeros(len(done),dtype=bool)
    reached[dc_of[0]] = True
    while not reached.all():
        new = step[reached[dc]]
        assert not reached[new].all(), ("proper transitive overgroup",int(t))
        reached[new] = True
    checks += 1
assert done.all()
print("M22: certified no proper transitive subgroup;",checks,
      "double-coset extensions after normalizer and inverse reductions.",flush=True)

# Stabilizers of a subset and of its complement are identical.
allbits = (1<<22)-1
family = np.full(1<<22,-1,dtype=np.int16)
family[0] = family[allbits] = -2
candidates = []
for mask in range(1,1<<21):
    if family[mask]!=-1:
        continue
    sub = [j for j in range(22) if mask>>j&1]
    im = image(sub)
    H = np.flatnonzero(im==mask)
    O = np.unique(im)
    assert len(O)*len(H)==N
    family[O] = family[O^allbits] = len(candidates)
    candidates.append((mask,H))
assert np.all(family!=-1)

used = set()
results = []
for i,(mask,H) in sorted(enumerate(candidates),key=lambda t:-len(t[1][1])):
    if i in used:
        continue
    remaining = set(range(22))
    subs = np.array([0],dtype=np.int32)
    while remaining:
        a = min(remaining)
        orb = set(P[H,a].tolist())
        remaining -= orb
        omask = sum(1<<b for b in orb)
        subs = np.concatenate((subs,subs|omask))
    containers = set(family[subs].tolist())-{-2}
    assert i in containers
    if any(len(candidates[j][1])>len(H) for j in containers):
        continue
    used.update(containers)
    h = len(H)
    counts = np.bincount(rc[H],minlength=len(x))
    marks = []
    for j,(_,_,k,phi,normorder) in enumerate(cyclic):
        m,r = divmod(int(counts[j])*normorder,h*phi)
        assert not r
        marks.append(m)
    assert sum(m*w for m,w in zip(marks,x))==N and marks[0]==N//h
    omitted = [(j,cyclic[j][2],x[j]) for j,m in enumerate(marks) if not m]
    D = sum(t[2] for t in omitted)
    assert D==sum(int(csize[c]) for c in range(len(creps)) if c not in set(cl[H]))
    results.append((N//h,D))
    if 325*D<=89*N:
        print("candidate subset stabilizer",mask,"ambient generators",list(map(list,gens)),
              "omitted (column,order,count)",omitted,"D",D,"margin",89*N-325*D)
print("M22: cyclic columns",len(x),"subset orbits up to complement",len(candidates),
      "all maximal (index,D)",sorted(results),"minimum",Fraction(min(d for _,d in results),N))
```
