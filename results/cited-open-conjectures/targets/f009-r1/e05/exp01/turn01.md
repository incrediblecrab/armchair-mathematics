```python
from itertools import permutations, product
from collections import Counter, defaultdict
from math import isqrt
import numpy as np

# Element 16*i+s sends e_j to (-1)^s[p[j]] e_p[j].
P = list(permutations(range(4)))
pi = {p:i for i,p in enumerate(P)}
pm = [[sum(1 << p[j] for j in range(4) if w >> j & 1)
       for w in range(16)] for p in P]
T = np.empty((384,384), dtype=np.int16)
for i,p in enumerate(P):
    for j,q in enumerate(P):
        T[16*i:16*i+16,16*j:16*j+16] = (
            16*pi[tuple(p[k] for k in q)] + np.bitwise_xor.outer(range(16),pm[i]))
inv = (T == 0).argmax(axis=1)
J = T[T,inv[:,None]].tolist()
mul = T.tolist()
bit = [1 << i for i in range(384)]
def mask(xs):
    return sum(bit[x] for x in xs)
def signed(g):
    return tuple((j+1)*(-1 if (g%16 >> j)&1 else 1) for j in P[g//16])

codes = {(0,15)}
for w in range(1,15):
    codes |= {tuple(sorted(set(c) | {a^w for a in c})) for c in codes}
codes = sorted(codes, key=lambda c:(len(c),c))
assert len(codes) == 16
pc = [{c:tuple(sorted(row[w] for w in c)) for c in codes} for row in pm]
ctype = {c:min(f[c] for f in pc) for c in codes}

# Enumerate actual subgroups along a subnormal series of prime indices.
# In an extension of K, the lifts of the chosen quotient generator form one K-coset.
groups = {1:((0,),())}
ambient = (0,)
chain = [(1<<i,2) for i in range(4)] + [
    (16*pi[p],n) for p,n in [((1,0,3,2),2),((2,3,0,1),2),
                               ((1,2,0,3),3),((1,0,2,3),2)]]
for a,n in chain:
    cos = tuple(mul[a][x] for x in ambient)
    add = {}
    for K,(els,gens) in groups.items():
        used = set()
        for x in cos:
            if x in used:
                continue
            xx = mul[x][x]
            xp = xx if n == 2 else mul[xx][x]
            if not (K & bit[xp]) or any(not (K & bit[J[x][s]]) for s in gens):
                continue
            lift = tuple(mul[x][k] for k in els)
            used.update(lift)
            h = els + lift
            if n == 3:
                h += tuple(mul[xx][k] for k in els)
            add[mask(h)] = (h,gens+(x,))
    groups.update(add)
    ambient += cos + (tuple(mul[a][x] for x in cos) if n == 3 else ())
assert len(set(ambient)) == 384
print("Actual B4 subgroups:",len(groups),flush=True)

# Literal box enumeration in degrees 1 and 2, also used to audit faces.
boxes = {}
for m in (1,2):
    X = np.array(list(product(range(-m,m+1),repeat=4)), dtype=int)
    parity = (X%2) @ (1 << np.arange(4))
    fixed = np.stack([
        np.all(X[:,np.argsort(p)] * [1-2*(s>>j&1) for j in range(4)] == X,axis=1)
        for p in P for s in range(16)])
    boxes[m] = X,parity,fixed
X,par,fx = boxes[1]
st = [mask(map(int,np.flatnonzero(col))) for col in fx.T]
qs = [i for i,q in enumerate(X) if np.count_nonzero(q) <= 2]
assert len(X)==81 and len(qs)==33
wits = {c:{i:np.flatnonzero(np.isin(par,c) &
            np.all((X[i]==0) | (X==X[i]),axis=1)).tolist() for i in qs} for c in codes}
def audit(c,H):
    out = {}
    for i in qs:
        k = H & st[i]
        j = next((j for j in wits[c][i] if (k & st[j]) == k),None)
        if j is None:
            return False,i,out
        out[i] = j
    return True,None,out

# Independent signed-cycle count, including an exact finite polynomiality test.
# (1-t^2)^5 times the fixed-count series has degree <=9, since each parity
# subsequence is polynomial of degree <=4. After multiplication by D, degree <=14.
ms = np.arange(15,dtype=np.int64)
even = 2*(ms//2)+1
odd = 2*ms+1-even
W = np.zeros((384,16,15),dtype=np.int64)
D = np.zeros((384,6),dtype=np.int64)
for g in range(384):
    p,s = P[g//16],g%16
    cycles = []
    left = set(range(4))
    den = [1,-1]
    while left:
        j = min(left)
        inds = []
        while j in left:
            left.remove(j)
            inds.append(j)
            j = p[j]
        b = sum(1<<k for k in inds)
        sg = (-1)**((b&s).bit_count())
        cycles.append((b,sg))
        k = len(inds)
        den = [u-v*sg for u,v in zip(den+[0]*k,[0]*k+den)]
    D[g] = den
    for w in range(16):
        v = np.ones(15,dtype=np.int64)
        for b,sg in cycles:
            if (w&b) not in (0,b) or (sg==-1 and w&b):
                v[:] = 0
                break
            if sg == 1:
                v *= odd if w&b else even
        W[g,w] = v

phi,poly,invbad = {},{},{}
invol = (np.diag(T)==0)
invol[0] = False
for c in codes:
    L = W[:,list(c),:].sum(axis=1)
    for m in (1,2):
        _,pa,fxm = boxes[m]
        assert np.array_equal(L[:,m],fxm[:,np.isin(pa,c)].sum(axis=1))
    A = np.zeros_like(L)
    for k in range(6):
        A[:,k:] += D[:,k,None]*L[:,:15-k]
    phi[c] = A
    poly[c] = np.all(A[:,5:]==0,axis=1)
    preserve = np.array([pc[g//16][c]==c for g in range(384)])
    assert np.all(A[preserve & poly[c],:5] == A[preserve & poly[c],4::-1])
    invbad[c] = invol & (~poly[c] | (np.abs(A[:,2])>A[0,2]))
assert (phi[(0,15)][0,2],phi[(0,15)][1,2]) == (22,26)

# Exact complex multiplicities via the split center over F_12289.
# 24 is the exponent of B4, 24 | 12288, and the prime does not divide |B4|.
# Class sums reduce compatibly with ordinary characters (choose a 24th root).
prime = 12289
grid = np.arange(prime,dtype=np.int64)
rng = np.random.default_rng(710)
def mi(x):
    return pow(int(x)%prime,-1,prime)
def matinv(A):
    r = len(A)
    B = np.concatenate((A.copy(),np.eye(r,dtype=np.int64)),axis=1)
    for i in range(r):
        piv = np.flatnonzero(B[i:,i])
        if not len(piv):
            return None
        j = i+int(piv[0])
        if j!=i:
            B[[i,j]] = B[[j,i]]
        row = B[i]*mi(B[i,i]) % prime
        B = (B-B[:,i,None]*row) % prime
        B[i] = row
    return B[:,r:]

def chartool(hs):
    hv = np.array(sorted(hs),dtype=int)
    lab = np.full(384,-1,dtype=int)
    reps,sizes = [],[]
    for x in hv:
        if lab[x]>=0:
            continue
        cl = sorted({J[h][x] for h in hs})
        lab[cl] = len(reps)
        reps.append(int(x))
        sizes.append(len(cl))
    r,n = len(reps),len(hs)
    ilen = np.array([mi(t) for t in sizes],dtype=np.int64)
    ij = lab[inv[reps]]
    where = lab[T[np.ix_(reps,inv[hv])]]
    indicator = np.eye(r,dtype=np.int64)[lab[hv]]
    # Select a central element whose powers span the center. All subsequent
    # steps are exact; a non-separating choice is detected and discarded.
    while True:
        f = rng.integers(prime,size=r,dtype=np.int64)
        A = (f[where] @ indicator) % prime
        B = np.empty((r,r),dtype=np.int64)
        v = np.eye(r,dtype=np.int64)[0]
        for j in range(r):
            B[:,j] = v
            v = (A@v)%prime
        R = matinv(B)
        if R is not None:
            break
    coef = (R@v)%prime
    z = np.ones(prime,dtype=np.int64)
    for t in coef[::-1]:
        z = (z*grid-t)%prime
    roots = np.flatnonzero(z==0)
    assert len(roots)==r
    V = np.ones((r,r),dtype=np.int64)
    for j in range(1,r):
        V[:,j] = V[:,j-1]*roots%prime
    S = V@R%prime  # S_ij = |class_j| chi_i(g_j)/dim_i.
    norm = (((S*S[:,ij])%prime) @ ilen)%prime
    d2 = [n*mi(a)%prime for a in norm]
    ds = np.array([isqrt(a) for a in d2],dtype=np.int64)
    assert sum(d2)==n and np.array_equal(ds**2,d2)
    M = S[:,ij]*ds[:,None]*mi(n)%prime
    chars = S*ds[:,None]%prime*ilen%prime
    return reps,sizes,ds,M,lab,chars

seen = set()
stats = defaultdict(Counter)
incl = Counter()
mindelta = None
near = {}
first_success = False
nB = 0
for H,(hs,gens) in groups.items():
    if H in seen:
        continue
    nB += 1
    N = [a for a in range(384) if all(H & bit[J[a][s]] for s in gens)]
    used = set()
    for a in range(384):
        if a not in used:
            seen.add(mask(J[a][x] for x in hs))
            used.update(mul[a][b] for b in N)
    ops = sorted({g//16 for g in N})
    stable = [c for c in codes if all(pc[g//16][c]==c for g in gens)]
    reps,sizes,ds,M,lab,chars = chartool(hs)
    hv = np.array(hs,dtype=int)
    store = {}
    for c in stable:
        f = phi[c][reps,2]
        mult = ((M@f + prime//2)%prime)-prime//2
        # The positive terms have dimension <=625+10 and the negative term
        # has dimension <=5*81. Thus the centered lift is unambiguous.
        assert ds@mult == f[0]
        good,ob,witness = audit(c,H)
        pol = bool(np.all(poly[c][hv]))
        iv = not np.any(invbad[c][hv])
        neg = int(mult.min())<0
        store[c] = (mult,good,iv,pol)
        if c != min(pc[a][c] for a in ops):
            continue
        typ = ctype[c]
        b = stats[typ]
        b["classes"] += 1
        b["face"] += good
        b["nonpoly"] += not pol
        b["neg2"] += neg
        b["poly_neg2"] += pol and neg
        b["invOK_neg2"] += iv and neg
        b["poly_invOK_neg2"] += pol and iv and neg
        b["face_neg2"] += good and neg
        b["face_nonpoly"] += good and not pol
        b["face_irreps"] += good*len(ds)
        b["face_zero_mult"] += good*int(np.count_nonzero(mult==0))
        if neg and iv and not good:
            key = (typ,pol)
            ex = (len(hs),c,tuple(signed(g) for g in gens),
                  int(mult.min()),tuple(map(int,X[ob])))
            if key not in near or ex<near[key]:
                near[key] = ex
        if good and (neg or not pol) and not first_success:
            first_success = True
            print("CANDIDATE code, signed generator images:",c,[signed(g) for g in gens])
            print("All pinned-pattern : fixed lattice witness pairs:",
                  [(X[i].tolist(),X[j].tolist()) for i,j in witness.items()])
            print("Class reps, sizes, phi2:",[signed(g) for g in reps],sizes,f.tolist())
            if neg:
                i = int(mult.argmin())
                print("Failing irrep degree, multiplicity, character row mod 12289:",
                      int(ds[i]),int(mult[i]),chars[i].tolist())
            if not pol:
                a = next(g for g in hs if not poly[c][g])
                print("Nonpolynomial element; D; coefficients 0..14:",
                      signed(a),D[a].tolist(),phi[c][a].tolist())
    # Same row of the very same character table on both sides of each inclusion.
    for c in stable:
        for e in stable:
            if len(e)!=2*len(c) or not set(c).issubset(e):
                continue
            if (c,e)!=min((pc[a][c],pc[a][e]) for a in ops):
                continue
            u,g0,i0,p0 = store[c]
            v,g1,i1,p1 = store[e]
            delta = v-u
            incl["covers"] += 1
            incl["irrep_comparisons"] += len(u)
            incl["decreased"] += int(np.sum(delta<0))
            incl["negative_to_negative"] += int(np.sum((u<0)&(v<0)))
            incl["negative_to_nonnegative"] += int(np.sum((u<0)&(v>=0)))
            incl["new_negative"] += int(np.sum((u>=0)&(v<0)))
            incl["survives_inv_repair"] += int((i1 and not i0)*np.sum((u<0)&(v<0)))
            incl["survives_face_repair"] += int((g1 and not g0)*np.sum((u<0)&(v<0)))
            md = int(delta.min())
            mindelta = md if mindelta is None else min(md,mindelta)

assert seen == set(groups)
print("B4 subgroup classes:",nB)
print("Per code type: word masks use bit j for coordinate j.")
for c,b in sorted(stats.items(),key=lambda z:(len(z[0]),z[0])):
    print(c,"labeled copies",sum(ctype[e]==c for e in codes),dict(b))
print("Inclusion orbits:",dict(incl),"minimum multiplicity change:",mindelta)
print("Smallest hidden negative by (code type, polynomiality);",
      "(group order, actual code, signed generators, minimum mult, witnessless pinned pattern):")
for k,v in sorted(near.items()):
    print(k,v)
print("First-coordinate flip control, all codes: code, sign mult, polynomial, face-valid")
for c in codes:
    print(c,int((phi[c][0,2]-phi[c][1,2])//2),bool(poly[c][1]),audit(c,3)[0])
```
