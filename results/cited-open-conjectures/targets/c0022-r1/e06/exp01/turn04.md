```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import isqrt, gcd
from time import monotonic
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

# M12:2 on the two complementary dodecads. Include stabilizers not obtained
# just from point partitions: cyclic normalizers, intersections, and overgroups.
start = monotonic()
E = tuple(range(24))
F = (1 << 24) - 1
def cycles(*cc):
    p = list(E)
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]): p[i-1] = j-1
    return tuple(p)
g = cycles(list(range(1,24)))
h = cycles([3,17,10,7,9],[4,13,14,19,5],[8,18,11,12,23],[15,20,22,21,16])
z = cycles([1,24],[2,23],[3,12],[4,16],[5,18],[6,10],[7,20],[8,14],
           [9,21],[11,17],[13,22],[15,19])
def mul(p,q): return tuple(p[j] for j in q)
def inv(p): return tuple(p.index(j) for j in E)
def PG(gg): return PermutationGroup([Permutation(list(p)) for p in gg])
def bits(w):
    while w:
        t = w & -w
        yield t.bit_length()-1
        w ^= t
def mask(c): return sum(1<<j for j in c)
@lru_cache(maxsize=60)
def move(p):
    tabs = []
    for j in (0,8,16):
        t = [0]*256
        for i in range(1,256):
            v = i & -i
            t[i] = t[i-v] | 1<<p[j+v.bit_length()-1]
        tabs.append(t)
    a,b,c = tabs
    return lambda x: a[x&255] | b[(x>>8)&255] | c[x>>16]

code = [0]
for j in range(12): code += [w^(0xc75<<j) for w in code]
code = {w|((w.bit_count()&1)<<23) for w in code}
O = {w for w in code if w.bit_count()==8}
D = {w for w in code if w.bit_count()==12}
a0 = min(D)
assert a0 < (F^a0)
U = {a0:E}
queue = [a0]
biggens = [g,h,z]
for w in queue:
    for p in biggens:
        v = move(p)(w)
        v = min(v,F^v)
        if v not in U: U[v]=mul(p,U[w]); queue.append(v)
assert len(U)==1288
gg = []
G = None
for w in queue:
    for p in biggens:
        v = move(p)(w)
        v = min(v,F^v)
        t = mul(inv(U[v]),mul(p,U[w]))
        if t==E or (G is not None and G.contains(Permutation(list(t)))): continue
        gg.append(t)
        G = PG(gg)
        if G.order()==190080: break
    if G is not None and G.order()==190080: break
assert G.order()==190080
N = 190080
nmax = isqrt(12*N)
A = np.empty((N,24),np.int8)
for i,p in enumerate(G.generate_schreier_sims(af=True)): A[i]=p
assert i+1==N
ie = int(np.flatnonzero((A==E).all(axis=1))[0])
A[[0,ie]] = A[[ie,0]]
base = list(bits(a0))[:5]
lut = np.full((24,)*5,-1,np.int32)
ids = np.arange(N,dtype=np.int32)
lut[tuple(A[:,base].T)] = ids
assert np.count_nonzero(lut>=0)==N
def prod(x,y): return lut[tuple(A[x,A[y,i]] for i in base)]
def gid(p): return int(lut[tuple(p[i] for i in base)])
inverse = lut[tuple(np.argsort(A,axis=1)[:,base].T)]
assert (prod(ids,inverse)==0).all()
def conjugation(t): return prod(prod(t,ids),inverse[t])
Cgen = [conjugation(gid(p)) for p in gg]
def components(maps,n):
    if not maps: return np.arange(n)
    v = np.stack(maps,axis=1).astype(np.int32)
    ptr = np.arange(0,v.size+1,v.shape[1],dtype=np.int32)
    return connected_components(csr_matrix((np.ones(v.size,np.int8),v.ravel(),ptr),
                                           shape=(n,n)),directed=False)[1]
print("M12:2 order, degree bound, base dodecad:",N,nmax,hex(a0),flush=True)

known, groups, cache = set(), [], {}
def register(H,tag):
    n = N//len(H)
    assert n*len(H)==N
    if not 6<=n<=nmax: return
    H = np.sort(np.asarray(H,np.int32))
    key = H.tobytes()
    if key in known: return
    groups.append((H,tag))
    known.add(key)
    orb = [H]
    for K in orb:
        for f in Cgen:
            J = np.sort(f[K])
            k = J.tobytes()
            if k not in known: known.add(k); orb.append(J)
def action(i):
    if i not in cache:
        H = groups[i][0]
        cs = np.full(N,-1,np.int16)
        reps = []
        for t in range(N):
            if cs[t]>=0: continue
            cs[prod(t,H)] = len(reps)
            reps.append(t)
        assert len(reps)*len(H)==N
        cache[i] = cs,np.asarray(reps,np.int32)
    return cache[i]
def suborbits(H,cs,R):
    lab = np.full(len(R),-1,np.int16)
    reps = []
    for j,t in enumerate(R):
        if lab[j]>=0: continue
        lab[cs[prod(H,t)]] = len(reps)
        reps.append(j)
    return lab,np.asarray(reps,np.int32)

# Every element class; both C_G(x) and N_G(<x>).
for t in np.unique(components(Cgen,N),return_index=True)[1]:
    if not t: continue
    powers = [0,int(t)]
    while True:
        j = int(prod(powers[-1],t))
        if not j: break
        powers.append(j)
    conj = prod(prod(ids,t),inverse)
    register(ids[conj==t],("centralizer",int(t)))
    register(ids[np.isin(conj,[j for i,j in enumerate(powers) if gcd(i,len(powers))==1])],
             ("cyclic normalizer",int(t)))
print("Cyclic seeds:",len(groups),flush=True)

# Geometric objects are unordered collections of masks. Count each orbit
# only once, and compute its actual stabilizer, not its abstract type.
pw = np.array([1<<j for j in E],np.int32)
@lru_cache(maxsize=20)
def images(w):
    v = np.zeros(N,np.int32)
    for j in bits(w): v |= pw[A[:,j]]
    return v
def geometry(S,name):
    remaining = set(S)
    ff = [move(p) for p in gg]
    while remaining:
        x = min(remaining)
        remaining.remove(x)
        orb = [x]
        for y in orb:
            for f in ff:
                v = tuple(sorted(f(t) for t in y))
                if v in remaining: remaining.remove(v); orb.append(v)
        if not 6<=len(orb)<=nmax: continue
        im = np.sort(np.stack([images(t) for t in x]),axis=0)
        H = ids[(im==np.asarray(x)[:,None]).all(axis=0)]
        assert len(H)*len(orb)==N
        register(H,(name,x))

for k in range(1,7):
    geometry(((mask(c),) for c in combinations(E,k)),("subsets",k))
geometry(((w,) for w in O),"octads")
geometry(((w,) for w in D),"dodecads")
geometry((tuple(sorted((w,F^w))) for w in D),"dodecad pairs")
disj = [tuple(sorted((a,b))) for a,b in combinations(O,2) if not a&b]
geometry(disj,"octad pairs")
geometry((tuple(sorted((a,b,F^a^b))) for a,b in disj),"trios")
tetrads = defaultdict(list)
for a in O:
    for c in combinations(bits(a),4):
        t = mask(c)
        tetrads[t].append(t^a)
geometry((tuple(sorted([t]+v)) for t,v in tetrads.items()),"sextets")
# All unordered equal-block partitions on either dodecad, restricted to
# 2x6, 3x4 and 4x3; split by the actual group, not by assumed Witt types.
def partitions(w,k):
    if not w: yield (); return
    p,*rest = list(bits(w))
    for c in combinations(rest,k-1):
        a = (1<<p)|mask(c)
        for q in partitions(w^a,k): yield (a,)+q
for k in (6,4,3):
    geometry((tuple(sorted(t)) for w in (a0,F^a0) for t in partitions(w,k)),
             ("dodecad partition",k))
print("Distinct cyclic/geometric seed subgroup classes:",len(groups),flush=True)

# Close under pairwise intersections with all conjugates and one-generator
# overgroups. The latter are computed on G/H, without enumerating words.
seedcount = len(groups)
pos = 0
while pos<len(groups) and monotonic()-start<225:
    H,_ = groups[pos]
    cs,R = action(pos)
    row,reps = suborbits(H,cs,R)
    for j in reps[1:]:
        t = R[j]
        v = cs[prod(t,R)]
        # Components on the H-suborbits give the orbits of <H,t>.
        edge = csr_matrix((np.ones(len(R),np.int16),(row,row[v])),
                          shape=(len(reps),len(reps)))
        lab = connected_components(edge,directed=False)[1]
        use = lab[row]==lab[0]
        if len(R)%int(use.sum())==0 and 6<=len(R)//int(use.sum())<=nmax:
            register(ids[use[cs]],("overgroup",pos,int(t)))
    for j in range(pos+1):
        K,_ = groups[j]
        ii,jj = (pos,j) if len(H)<=len(K) else (j,pos)
        Hsmall = groups[ii][0]
        if (N//len(Hsmall))*2>nmax: continue
        c2,R2 = action(jj)
        raw,rr = suborbits(Hsmall,c2,R2)
        sizes = np.bincount(raw)
        for a,v in enumerate(rr):
            if sizes[a]==1 or (N//len(Hsmall))*int(sizes[a])>nmax: continue
            t = R2[v]
            sub = Hsmall[c2[prod(Hsmall,t)]==v]
            register(sub,("intersection",ii,jj,int(t)))
    pos += 1
print("Closure processed/classes:",pos,len(groups),"complete",pos==len(groups),flush=True)

count, ranks, misses = Counter(), Counter(), []
answers = defaultdict(list)
for i,(H,tag) in enumerate(groups):
    cs,R = action(i)
    row,rr = suborbits(H,cs,R)
    r = len(rr)
    ranks[r] += 1
    if not 6<=r<=12: continue
    count["actions"] += 1
    Y = R[rr]
    tr = row[cs[inverse[Y]]]
    assert np.array_equal(tr[tr],np.arange(r))
    P = np.empty((r,r,r),np.int32)
    for v,t in enumerate(Y):
        dest = row[cs[prod(t,R)]]
        P[:,v,:] = np.bincount(r*row+dest,minlength=r*r).reshape(r,r)
    atoms = [tuple(sorted({t,int(tr[t])})) for t in range(1,r) if t<=tr[t]]
    for m in range(1,min(r-5,len(atoms))+1):
        for chosen in combinations(atoms,m):
            I = tuple(t for a in chosen for t in a)
            if len(I)>r-5: continue
            count["unions"] += 1
            T = P[list(I)].sum(axis=0)
            L = np.full(r,-1,int)
            L[0] = d = 0
            front = L==0
            while True:
                front = T[front].any(axis=0) & (L<0)
                if not front.any(): break
                d += 1
                L[front] = d
            if (L<0).any(): count["disconnected"]+=1; continue
            if d<5: count["short"]+=1; continue
            M = np.stack([T[:,L==j].sum(axis=1) for j in range(d+1)],axis=1)
            B = [M[L==j][0] for j in range(d+1)]
            bad = next((j for j in range(d+1) if not (M[L==j]==B[j]).all()),None)
            if bad is not None:
                count["nonDR"]+=1
                if len(misses)<4:
                    misses.append((len(R),r,I,d,bad,np.unique(M[L==bad],axis=0).tolist()))
                continue
            b = tuple(int(B[j][j+1]) for j in range(d))
            c = tuple(int(B[j][j-1]) for j in range(1,d+1))
            count["DR"]+=1
            answers[b,c].append((i,len(R),r,I,Y[list(I)].tolist()))
print("M12:2 rank histogram:", sorted(ranks.items()))
print("M12:2 screen:",dict(count),"distinct arrays",len(answers))
print("Failures (degree,rank,union,d,bad layer,neighbor rows):",misses)

def certify(b,c):
    x=sp.Symbol("x")
    d,k=len(b),b[0]
    b,c=b+(0,),(0,)+c
    one=sp.Poly(1,x,domain=sp.QQ)
    lin=lambda v:sp.Poly(x-v,x,domain=sp.QQ)
    u=[one,lin(0).mul_ground(sp.Rational(1,k))]
    prev,chi=one,lin(0)
    for j in range(1,d+1):
        t=lin(k-b[j]-c[j])
        prev,chi=chi,t*chi-b[j-1]*c[j]*prev
        if j<d: u.append((t*u[-1]-c[j]*u[-2]).mul_ground(sp.Rational(1,b[j])))
    roots=chi.intervals(eps=sp.Rational(1,10**12))
    assert len(roots)==d+1 and all(m==1 for _,m in roots)
    box=roots[-2][0]
    def delta(i,j):
        p=i*i*(one-u[j])-j*j*(one-u[i])
        l,h=box
        if l==h: return p.eval(l)
        if p.is_zero or p.gcd(chi).count_roots(l,h): return 0
        while True:
            a=b=0
            for z in p.all_coeffs():
                v=a*l,a*h,b*l,b*h
                a,b=min(v)+z,max(v)+z
            if a>0: return "+ (certified)"
            if b<0: return "- (certified)"
            l,h=chi.refine_root(l,h,eps=(h-l)/8)
    return sp.factor(chi.as_expr()),box,[(i,delta(i,d-1),delta(i,d)) for i in range(d//2+1,d-1)],delta(d-1,d)
for (b,c),src in answers.items():
    i,n,r,I,Y=src[0]
    H,tag=groups[i]
    hh=[]
    J=None
    for v in H[1:]:
        p=Permutation(A[v].tolist())
        if J is None or not J.contains(p):
            hh.append(p)
            J=PermutationGroup(hh)
            if J.order()==len(H): break
    assert J.order()==len(H)
    print("array",b,c,"number",len(src),"degree/rank",n,r,"source",tag,
          "H generators (zero-based)",[p.cyclic_form for p in hh],
          "adjacency representatives",[Permutation(A[v].tolist()).cyclic_form for v in Y],
          "certificate",certify(b,c))
```
