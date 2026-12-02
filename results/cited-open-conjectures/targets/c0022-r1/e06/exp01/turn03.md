```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

# Exhaust all M11/H up to conjugacy of H, not just selected geometric actions.
e = tuple(range(11))
def perm(*cycles):
    p = list(e)
    for c in cycles:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i-1] = j-1
    return tuple(p)
gens = [perm(list(range(1,12))), perm([3,7,11,8],[4,10,5,6])]
elts = [e]
index = {e:0}
for q in elts:
    for p in gens:
        z = tuple(p[i] for i in q)
        if z not in index:
            index[z] = len(elts)
            elts.append(z)
N = len(elts)
assert N == 7920
G = tuple(index[p] for p in gens)
A = np.asarray(elts, dtype=np.int16)
allids = np.arange(N,dtype=np.int16)
unit = allids[:1]
# Sharp 4-transitivity gives a compact exact multiplication oracle.
lut = np.full((11,)*4,-1,dtype=np.int16)
lut[tuple(A[:,:4].T)] = allids
assert np.count_nonzero(lut >= 0) == N
def prod(x,y):
    return lut[tuple(A[x,A[y,i]] for i in range(4))]
inverse = lut[tuple(np.argsort(A,axis=1)[:,:4].T)]
assert (prod(allids,inverse)==0).all()
@lru_cache(maxsize=200)
def left(t): return prod(t,allids)
@lru_cache(maxsize=200)
def right(t): return prod(allids,t)
@lru_cache(maxsize=100)
def conj(t): return left(t)[right(int(inverse[t]))]

def closure(gs, seed=unit):
    if not gs: return unit
    maps = [right(int(t)) for t in gs]
    seen = np.zeros(N,bool)
    seen[seed] = True
    size = len(seed)
    front = seed
    while len(front):
        w = np.concatenate([p[front] for p in maps])
        front = np.unique(w[~seen[w]])
        seen[front] = True
        size += len(front)
        if 2*size>N: return allids
    return allids[seen]

def generators_for(H):
    if len(H)==N: return G
    gs, K = [], unit
    present = np.zeros(N,bool)
    present[0] = True
    for t in H:
        if present[t]: continue
        gs.append(int(t))
        K = closure(gs,K)
        if len(K)==len(H): break
        present[K] = True
    assert np.array_equal(K,H)
    return tuple(gs)

def components(maps,n):
    if not maps: return np.arange(n)
    q = np.stack(maps,axis=1).astype(np.int32)
    ptr = np.arange(0,q.size+1,q.shape[1],dtype=np.int32)
    return connected_components(csr_matrix((np.ones(q.size,np.int8),q.ravel(),ptr),
                                           shape=(n,n)),directed=False)[1]

classes, known = [], set()
fixed_conj = [conj(t) for t in G]
def register(H,gs):
    key = H.tobytes()
    if key in known: return
    known.add(key)
    orbit = [H]
    for K in orbit:
        for f in fixed_conj:
            J = np.sort(f[K])
            k = J.tobytes()
            if k not in known:
                known.add(k)
                orbit.append(J)
    classes.append((H,gs,len(orbit)))

register(unit,())
extensions = 0
for H,hs,orbitlen in classes:
    if len(H)==N: continue
    inH = np.zeros(N,bool)
    inH[H] = True
    norm = np.ones(N,bool)
    for t in hs:
        norm &= inH[prod(right(t),inverse)]
    assert int(norm.sum())*orbitlen==N
    ns = generators_for(allids[norm])
    # Left/right multiplication by H leaves <H,t> unchanged.
    # Conjugation by N(H) changes it only to a conjugate. These moves
    # therefore suffice to discard redundant one-generator extensions.
    maps = [f(t) for t in hs for f in (left,right)] + [conj(t) for t in ns]
    tag = components(maps,N)
    for t in np.unique(tag,return_index=True)[1]:
        t = int(t)
        if inH[t]: continue
        extensions += 1
        gs = hs+(t,)
        register(closure(gs,H),gs)
print("M11 subgroup classes, individual subgroups, extension orbits:",
      len(classes),len(known),extensions,flush=True)
print("class histogram by subgroup order:",sorted(Counter(len(H) for H,_,_ in classes).items()))

def cycles(t):
    p = elts[t]
    seen = set()
    out = []
    for i in e:
        if i in seen: continue
        c = []
        while i not in seen:
            seen.add(i)
            c.append(i+1)
            i = p[i]
        if len(c)>1: out.append(tuple(c))
    return tuple(out)

counts, actions, failures, sources = Counter(), [], [], defaultdict(list)
for H,hs,_ in classes:
    n = N//len(H)
    if n<6 or n*n>12*N: continue
    coset = np.full(N,-1,np.int32)
    reps = []
    for g in range(N):
        if coset[g]>=0: continue
        coset[prod(g,H)] = len(reps)
        reps.append(g)
    reps = np.asarray(reps,np.int16)
    assert len(reps)==n and reps[0]==0
    raw = components([coset[left(t)[reps]] for t in hs],n)
    _,first,lab = np.unique(raw,return_index=True,return_inverse=True)
    order = np.argsort(first)
    Y = reps[first[order]]
    row = np.argsort(order)[lab]
    r = len(Y)
    actions.append((n,r))
    if not 6<=r<=12: continue
    counts["schemes"] += 1
    tr = row[coset[inverse[Y]]]
    assert np.array_equal(tr[tr],np.arange(r))
    P = np.empty((r,r,r),np.int32)
    for h,y in enumerate(Y):
        dest = row[coset[prod(y,reps)]]
        P[:,h,:] = np.bincount(r*row+dest,minlength=r*r).reshape(r,r)
    atoms = [tuple(sorted({i,int(tr[i])})) for i in range(1,r) if i<=tr[i]]
    for m in range(1,min(r-5,len(atoms))+1):
        for chosen in combinations(atoms,m):
            I = tuple(i for atom in chosen for i in atom)
            if len(I)>r-5: continue
            counts["unions"] += 1
            T = P[list(I)].sum(axis=0)
            L = np.full(r,-1,int)
            L[0] = d = 0
            front = L==0
            while True:
                front = T[front].any(axis=0) & (L<0)
                if not front.any(): break
                d += 1
                L[front] = d
            if (L<0).any(): counts["disconnected"]+=1; continue
            if d<5: counts["short"]+=1; continue
            M = np.stack([T[:,L==j].sum(axis=1) for j in range(d+1)],axis=1)
            bad = next((j for j in range(d+1) if len(np.unique(M[L==j],axis=0))>1),None)
            source = (n,r,tuple(cycles(t) for t in hs),tuple(cycles(Y[i]) for i in I))
            if bad is not None:
                counts["not_DR"]+=1
                if len(failures)<4:
                    failures.append((source,d,bad,np.unique(M[L==bad],axis=0).tolist()))
                continue
            B = [M[L==j][0] for j in range(d+1)]
            b = tuple(int(B[j][j+1]) for j in range(d))
            c = tuple(int(B[j][j-1]) for j in range(1,d+1))
            counts["DR"]+=1
            sources[b,c].append(source)

def certify(b,c):
    x = sp.Symbol("x")
    d,k = len(b),b[0]
    b,c = b+(0,), (0,)+c
    one = sp.Poly(1,x,domain=sp.QQ)
    lin = lambda a: sp.Poly(x-a,x,domain=sp.QQ)
    u = [one,lin(0).mul_ground(sp.Rational(1,k))]
    prev,chi = one,lin(0)
    for j in range(1,d+1):
        t = lin(k-b[j]-c[j])
        prev,chi = chi,t*chi-b[j-1]*c[j]*prev
        if j<d: u.append((t*u[-1]-c[j]*u[-2]).mul_ground(sp.Rational(1,b[j])))
    roots = chi.intervals(eps=sp.Rational(1,10**18))
    assert len(roots)==d+1 and all(m==1 for _,m in roots)
    box = roots[-2][0]
    def D(i,j):
        F = i*i*(one-u[j])-j*j*(one-u[i])
        l,h = box
        if l==h: return F.eval(l)
        if F.is_zero or F.gcd(chi).count_roots(l,h): return 0
        while True:
            lo=hi=0
            for z in F.all_coeffs():
                v = (lo*l,lo*h,hi*l,hi*h)
                lo,hi = min(v)+z,max(v)+z
            if lo>0 or hi<0: return (lo,hi)
            l,h = chi.refine_root(l,h,eps=(h-l)/8)
    return (sp.factor(chi.as_expr()),box,
            [(i,D(i,d-1),D(i,d)) for i in range(d//2+1,d-1)],D(d-1,d))

print("All degree-eligible M11 actions (degree,rank):",sorted(actions))
print("Exhaustive rank 6..12 M11 screen:",dict(counts))
print("Failure witnesses (source,diameter,first bad layer,distinct neighbor-count rows):",failures)
for (b,c),ids in sources.items():
    print("array",b,c,"number",len(ids),"source (degree,rank,H gens,adjacent double-coset reps)",
          ids[0],"certificate",certify(b,c))
```
