```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, gcd
from random import Random

# Classify all six-point complements by their pair-sum equalities and
# count the multi-witness holes compatible with a largest anchored hole.
# Only types whose bound exceeds 64 need a finer compatibility search.
s = 6
pairs = list(combinations_with_replacement(range(s), 2))
rows = []
for p, q in combinations(pairs, 2):
    if set(p).isdisjoint(q):
        rows.append((*p, *q))
index = {r:i for i,r in enumerate(rows)}
L = len(rows)

def relabel(r, p):
    i,j,k,h = r
    a,b = sorted((tuple(sorted((p[i],p[j]))), tuple(sorted((p[k],p[h])))))
    return index[(*a,*b)]

images = [[relabel(r,p) for r in rows] for p in permutations(range(s))]
bitimages = [[1 << x for x in z] for z in images]
P = 257
rng = Random(606)
types, passes, best = Counter(), Counter(), Counter()
samples = defaultdict(list)
seen = set()

def bound(C,n):
    # All windows through an anchored point, relative to that point,
    # are C-c_j. Equal differences are the only coordinate identifications.
    diff = sorted({(x-y)%n for x in C for y in C})
    enc = {x:1<<i for i,x in enumerate(diff)}
    sub = []
    for y in C:
        a = [0]
        for x in C:
            bit = enc[(x-y)%n]
            a += [v|bit for v in a]
        sub.append(a)
    windows = [a[-1] for a in sub]
    roots = []
    for h in range(1,1<<s):
        i = (h & -h).bit_length()-1
        H = sub[i][h]
        js = tuple(j for j,W in enumerate(windows) if not H & ~W)
        if len(js) >= 2:
            roots.append((h,js))
    candidates = [[{0} for k in range(s+1)] for j in range(s)]
    for j in range(s):
        for h,_ in roots:
            candidates[j][h.bit_count()].add(sub[j][h])
        for k in range(1,s+1):
            candidates[j][k].update(candidates[j][k-1])
    bysize = [1]*(s+1)
    for h,js in roots:
        k = h.bit_count()
        bysize[k] = max(bysize[k], len(set.union(*(candidates[j][k] for j in js))))
    return tuple(bysize[1:])

def record(C,n,k):
    assert len(set(C)) == s
    z = [a for a,(i,j,u,v) in enumerate(rows) if (C[i]+C[j]-C[u]-C[v])%n == 0]
    key = sum(1<<a for a in z)
    if key in seen:
        return
    seen.update(sum(p[a] for a in z) for p in bitimages)
    details = bound(C,n)
    u = max(details)
    types[k] += 1
    best[k] = max(best[k],u)
    if u > 64:
        passes[k] += 1
        if len(samples[k]) < 8:
            samples[k].append((n,C,details))

# A component of the solution of independent pair relations has points
# c_i = F_i/D + sum_j A[j][i] y_j in Q/Z. Keep all components, not
# just one representative with a particular torsion offset.
def bez(a,b):
    if b == 0:
        return abs(a), (1 if a>=0 else -1), 0
    g,x,y = bez(b,a%b)
    return g,y,x-(a//b)*y

def impose(A,D,Fs,row):
    i,j,k,h = row
    def ev(z):
        return z[i]+z[j]-z[k]-z[h]
    A = list(A)
    for t in range(1,len(A)):
        a,b = ev(A[0]),ev(A[t])
        if not b:
            continue
        g,u,v = bez(a,b)
        X,Y = A[0],A[t]
        A[0] = tuple(u*x+v*y for x,y in zip(X,Y))
        A[t] = tuple((-b//g)*x+(a//g)*y for x,y in zip(X,Y))
    g = ev(A[0])
    if not g:
        return None
    if g < 0:
        g = -g
        A[0] = tuple(-x for x in A[0])
    X, A = A[0], tuple(A[1:])
    E = g*D
    eq = [(i,j) for i,j in combinations(range(s),2) if all(y[i]==y[j] for y in A)]
    out = set()
    for F in Fs:
        f = ev(F)
        for t in range(g):
            G = tuple((g*a+(t*D-f)*x)%E for a,x in zip(F,X))
            if all(G[i] != G[j] for i,j in eq):
                out.add(G)
    return (A,E,tuple(out)) if out else None

def generic(A,D,Fs,k):
    # Choose one mod-P assignment retaining precisely the pair-sum
    # identities of the integer free columns. Check the partition size;
    # reducing or projecting can merge blocks but cannot split one.
    distinct = len({tuple(a[i]+a[j] for a in A) for i,j in pairs})
    for trial in range(1000):
        w = [rng.randrange(1,P) for _ in A]
        y = tuple(sum(v*a[i] for v,a in zip(w,A))%P for i in range(s))
        if len({(y[i]+y[j])%P for i,j in pairs}) == distinct:
            break
    else:
        raise AssertionError("separator not found")
    assert gcd(P,D) == 1
    for F in Fs:
        record(tuple((P*f+D*v)%(P*D) for f,v in zip(F,y)),P*D,k)

# Mark independent constraint tuples up to S6. Combinadic indexing
# keeps the largest orbit table below 9 MB.
K = [[comb(i,j) for i in range(L)] for j in range(5)]
def addr(J):
    return sum(K[j][i] for j,i in enumerate(J,1))

A = tuple(tuple(int(i==j) for i in range(s)) for j in range(1,s))
levels = [((),A,1,((0,)*s,))]
generic(A,1,((0,)*s,),0)
for k in range(1,5):
    marked = bytearray(comb(L,k))
    nxt = []
    num = comps = 0
    for J,A,D,Fs in levels:
        for i,row in enumerate(rows):
            if i in J:
                continue
            H = tuple(sorted((*J,i)))
            u = addr(H)
            if marked[u]:
                continue
            marked[u] = 1
            q = impose(A,D,Fs,row)
            if q is None:
                continue
            for p in images:
                marked[addr(sorted(p[a] for a in H))] = 1
            AA,DD,FF = q
            # The product of successive gcd's is a maximal-minor gcd.
            # Each row is a sum of two directed incidence vectors, so
            # total unimodularity and multilinearity bound it by 2^k.
            assert DD <= 2**k
            generic(AA,DD,FF,k)
            num += 1
            comps += len(FF)
            if k < 4:
                nxt.append((H,AA,DD,FF))
    levels = nxt
    print("rank",k,"extendable_basis_orbits",num,"components",comps,
          "pair_types",types[k],"coarse_survivors",passes[k],"worst",best[k],
          flush=True)

# Full rational rank forces normalized order <=2^5 by the same
# determinant bound. Dividing by the common gcd loses no anchored
# holes: every nonempty hole in the family lies in the same coset.
finite = 0
for n in range(6,33):
    visited = set()
    units = [a for a in range(1,n) if gcd(n,a)==1]
    for x in combinations(range(1,n),5):
        C = (0,)+x
        if C in visited or gcd(n,*x)!=1:
            continue
        visited.update(tuple(sorted(a*(j-i)%n for j in C)) for a in units for i in C)
        # All lower-rank signatures were inserted before this loop.
        record(C,n,5)
        finite += 1
print("c=6 all_orders", "relation_rows",L,"finite_affine_reps",finite,
      "labeled_pair_types",len(seen),"types_by_rank",sorted(types.items()),
      "survivors_above_64",sorted(passes.items()),"max_upper",sorted(best.items()),
      flush=True)
for k,S in sorted(samples.items()):
    print("rank",k,"first_survivors_(n,C,bounds_by_max_hole_size)",S,flush=True)
```
