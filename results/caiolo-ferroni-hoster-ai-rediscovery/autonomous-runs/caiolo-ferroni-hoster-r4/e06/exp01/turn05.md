```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import product
from math import comb, gcd, prod
from random import Random
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
n = 11
top = (1 << n) - 1
E = sorted({tuple(sorted(e)) for e in
            [(i, (i+1) % n) for i in range(n)] +
            [(0, 2), (1, n//2), (2, n-2), (0, n//2+1)]})
q = len(E)
d = (n-1)//2
rng = Random(73031)
for _ in range(13+15):
    rng.choice((1, 2))
seed_m = tuple(rng.choice((1, 2)) for _ in E)
previous_G = (84627, 86590850, 3902005005, 28109629947, 37357253472, 4698965203)
print("edges", E, "rank-11 vector regenerated from turn-1 seed", seed_m, flush=True)

I, blocks, trees, mf, possible, subs = [], [], [], [], [], []
for u in range(top+1):
    ids = tuple(i for i, (a,b) in enumerate(E) if u >> a & 1 and u >> b & 1)
    I.append(ids)
    cs = [1 << i for i in range(n) if u >> i & 1]
    for i in ids:
        a,b = E[i]
        A = next(c for c in cs if c >> a & 1)
        B = next(c for c in cs if c >> b & 1)
        if A != B:
            cs.remove(A)
            cs.remove(B)
            cs.append(A | B)
    blocks.append(cs)
    js = [tuple(i for i in ids if c >> E[i][0] & 1) for c in cs]
    trees.append([J for c,J in zip(cs,js) if len(J) == c.bit_count()-1])
    mf.append(u.bit_count()-len(cs))
    possible.append(all(c.bit_count() > 1 for c in cs))
    sub = []
    if u and possible[u]:
        w = (u-1) & u
        while True:
            if possible[w]:
                sub.append(w)
            if not w:
                break
            w = (w-1) & u
    subs.append(sub)

forest = np.zeros(1 << q, dtype=bool)
support = [0]*(1 << q)
pop = np.array([s.bit_count() for s in range(1 << q)])
for s in range(1 << q):
    par = list(range(n))
    k, vs = s, 0
    while k:
        z = k & -k
        a,b = E[z.bit_length()-1]
        vs |= (1 << a) | (1 << b)
        while a != par[a]:
            a = par[a]
        while b != par[b]:
            b = par[b]
        if a == b:
            break
        par[a] = b
        k ^= z
    else:
        forest[s] = True
        support[s] = vs

def direct(m):
    # Literal signed reversed-characteristic recurrence, not Props. 4.6-4.7.
    # Z[T,S] counts lower flats of type S in upper type T. Row-oriented
    # incidence aggregation reverses products, so M=Z^{-1} aggregates mu.
    ff = [[0]*(n+1) for _ in range(top+1)]
    for s0 in np.flatnonzero(forest):
        s = int(s0)
        k, weight = s, 1
        while k:
            z = k & -k
            weight *= m[z.bit_length()-1]
            k ^= z
        ff[support[s]][s.bit_count()] += weight
    for v in range(n):
        bit = 1 << v
        for u in range(top+1):
            if u & bit:
                ff[u] = [a+b for a,b in zip(ff[u],ff[u^bit])]

    valid = [all(sum(m[i] for i in I[c]) >= c.bit_count() for c in cs)
             for cs in blocks]
    states = [(u,k) for u in range(top+1) if valid[u]
              for k in range(mf[top^u]+1)]
    idx = {s:i for i,s in enumerate(states)}
    ranks = [u.bit_count()+k for u,k in states]
    X = 1 << ((sum(m)**n).bit_length()+n)
    xp = [(-X)**i for i in range(n+1)]
    M, H, J = [], [], []
    for T,(u,k) in enumerate(states):
        r = ranks[T]
        Z = {}
        for w in [u]+subs[u]:
            if not valid[w]:
                continue
            D = u^w
            for e in range(mf[D]+1):
                c = ff[D][e]
                if not c:
                    continue
                for j in range(k+1):
                    S = idx[w,e+j]
                    if S != T:
                        assert S < T and ranks[S] < r
                        Z[S] = Z.get(S,0)+c*comb(k,j)
        row = {T:1}
        for W,c in Z.items():
            for S,v in M[W].items():
                row[S] = row.get(S,0)-c*v
        M.append(row)
        if not r:
            H.append(1)
            J.append(1)
            continue
        assert sum(row.values()) == 0
        # J[W] = sum_S H[S] (-X)^(rk W-rk S) M[W,S].
        # Sum over W in chi^rev, omitting S=T before division by X-1.
        tail = sum(v*xp[r-ranks[S]]*H[S] for S,v in row.items() if S != T)
        numerator = tail + sum(c*(-1)**(r-ranks[W])*J[W] for W,c in Z.items())
        h, rem = divmod(numerator, X-1)
        assert not rem
        H.append(h)
        J.append(h+tail)
    h = H[-1]
    coeff = []
    for _ in range(n):
        h,c = divmod(h,X)
        coeff.append(c)
    assert h == 0 and coeff == coeff[::-1]
    residual = coeff[:]
    gamma = []
    for i in range(d+1):
        a = residual[i]
        gamma.append(a)
        for j in range(n-2*i):
            residual[i+j] -= a*comb(n-1-2*i,j)
    assert not any(residual)
    return tuple(gamma), tuple(coeff), len(states)

direct_G, direct_H, ntypes = direct(seed_m)
print("signed reversed-chi audit", "types", ntypes, "H ascending", direct_H,
      "G", direct_G, "matches turn-1 polynomial", direct_G == previous_G, flush=True)

fdata = []
for ids in I:
    masks = np.array([0], dtype=np.int64)
    for i in ids:
        masks = (masks[:,None]+np.array([0,1 << i])).ravel()
    g = np.flatnonzero(forest[masks])
    fdata.append((g, pop[masks[g]]))

@lru_cache(None)
def kernel(r,s,dual):
    k = r-s-int(dual)
    assert r > s
    mat = np.zeros((s//2+1, (r-int(dual))//2+1),dtype=np.int64)
    for i in range(mat.shape[0]):
        for j in range(k//2+1):
            mat[i,i+j] = (-1)**(r-s+1+j)*comb(k-j,j)
    return mat

def tensor(ops,dtype):
    # -1 is a free axis with coordinates eval(1),eval(2),eval(3)-eval(2).
    # 0 is a fixed difference; positive operations are fixed evaluations.
    axes = [tuple(i for i in ids if ops[i] == -1) for ids in I]
    diff = [{i for i in ids if ops[i] == 0} for ids in I]
    F = {}
    def forest_coeff(u):
        if u not in F:
            ids, L = I[u], mf[u]+1
            g,j = fdata[u]
            f = np.zeros((1 << len(ids),L),dtype=dtype)
            f[g,j] = 1
            f = f.reshape((2,)*len(ids)+(L,))
            live = list(ids)
            for i in (i for i in ids if ops[i] != -1):
                ax = live.index(i)
                v = np.moveaxis(f,ax,0)
                f = v[1] if ops[i] == 0 else v[0]+ops[i]*v[1]
                live.pop(ax)
            for ax in range(len(live)):
                v = np.moveaxis(f,ax,0)
                f = np.moveaxis(np.stack((v[0]+v[1],v[0]+2*v[1],v[1])),0,ax)
            F[u] = f.reshape(-1,L)
        return F[u]
    A = [None]*(top+1)
    for u in range(top+1):
        if not possible[u]:
            continue
        iu = axes[u]
        invalid = [tuple(iu.index(i) for i in J if ops[i] == -1)
                   for J in trees[u] if all(ops[i] in (1,-1) for i in J)]
        if () in invalid:
            continue
        splits = []
        for w in subs[u]:
            D = u^w
            if A[w] is None or diff[u]-diff[D]-diff[w]:
                continue
            order = axes[D]+axes[w]
            perm = tuple(order.index(i) for i in iu if i in order)+(len(order),)
            sl = tuple(slice(None) if i in order else slice(0,2) for i in iu)
            shape = tuple(3 if i in order else 1 for i in iu)
            splits.append((w,forest_coeff(D),3**len(axes[w]),len(order),perm,sl,shape))
        outlist = []
        a,dual = u.bit_count(),u == top
        for k in range(mf[top^u]+1):
            r = a+k
            L = (r-int(dual))//2+1
            out = np.zeros((3,)*len(iu)+(L,),dtype=dtype)
            if r == 0:
                out[0] = 1
            for j in range(k):
                out += comb(k,j)*(outlist[j] @ kernel(r,a+j,dual))
            for w,f,nw,ell,perm,sl,shape in splits:
                b = w.bit_count()
                B = np.empty((f.shape[1],nw,L),dtype=dtype)
                for e in range(f.shape[1]):
                    v = A[w][e].reshape(nw,-1) @ kernel(r,b+e,dual)
                    for j in range(1,k+1):
                        v += comb(k,j)*(A[w][e+j].reshape(nw,-1) @ kernel(r,b+e+j,dual))
                    B[e] = v
                z = (f @ B.reshape(f.shape[1],-1)).reshape((3,)*ell+(L,))
                out[sl] += z.transpose(perm).reshape(shape+(L,))
            for J0 in invalid:
                out[tuple(0 if i in J0 else slice(None) for i in range(len(iu)))] = 0
            outlist.append(out)
        A[u] = outlist
    return A[-1][0]

scalar_G = tuple(map(int,tensor(seed_m,object)))
print("independent scalar augmented recurrence", scalar_G, flush=True)
assert scalar_G == direct_G
upper = tuple(map(int,tensor((3,)*q,object)))
# Adding a copy preserves rank and simplicity; Thm 6.6 gives
# coefficientwise gamma monotonicity. This bounds all decoded differences.
bound = (1 << q)*max(upper)
assert bound < 1 << 63
print("all-three G", upper, "signed int64 decoding bound", bound, flush=True)

def prim(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return a
    g = abs(reduce(gcd,a))
    return [v//g for v in a]

def sturm(g):
    P = prim(list(map(int,g)))
    seq = [P,prim([i*P[i] for i in range(1,len(P))])]
    while seq[-1]:
        a,b = seq[-2][:],seq[-1]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            c = a[-1] if b[-1] > 0 else -a[-1]
            a = [abs(b[-1])*v for v in a]
            for i,v in enumerate(b):
                a[shift+i] -= c*v
            a = prim(a)
        seq.append([-v for v in a])
    seq.pop()
    if len(seq[-1]) > 1:
        Q = sp.Poly.from_list(P[::-1],sp.Symbol("t")).sqf_part()
        return sturm(Q.all_coeffs()[::-1])
    def changes(v):
        s = [x>0 for x in v if x]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return len(P)-1,changes([(-1)**(len(s)-1)*s[-1] for s in seq]),changes([s[0] for s in seq])

seps = [(-3,1),(-1,2),(-1,14),(-1,64)]
forms = [(1,0,1)]+[(a,b,(-1)**(d-j)) for j,(a,b) in enumerate(seps,1)]+[(0,1,1)]
mins = [None]*len(forms)
base_mins = [None]*len(forms)
negs = [0]*len(forms)
census = Counter()
matches, nz = [], 0
seed_checked = False
for prefix in product((1,2,0),repeat=3):
    T = tensor(prefix+(-1,)*(q-3),np.int64)
    rows = T.reshape(-1,d+1)
    used = np.any(rows != 0,axis=1)
    nz += int(used.sum())
    base = None
    if 0 not in prefix:
        base = T[(slice(0,2),)*(q-3)].reshape(-1,d+1)
        if prefix == seed_m[:3]:
            at_seed = tuple(map(int,T[tuple(z-1 for z in seed_m[3:])]))
            assert at_seed == direct_G
            seed_checked = True
        def unrank(i):
            return prefix+tuple(1+int(x) for x in np.unravel_index(i,(2,)*(q-3)))
        for i in np.flatnonzero(np.all(base == previous_G,axis=1)):
            matches.append(unrank(int(i)))
        for i,g in enumerate(base):
            s = sturm(g)
            census[s] += 1
            if s[1]-s[2] != s[0]:
                m = unrank(i)
                G,H,_ = direct(m)
                assert G == tuple(g)
                print("DEFICIT", E, m, "direct H", H, "G", G, "Sturm", s, flush=True)
                raise SystemExit
    mx = list(map(int,np.max(np.abs(rows),axis=0)))
    for j,(a,b,sgn) in enumerate(forms):
        weights = [sgn*a**i*b**(d-i) for i in range(d+1)]
        dt = object if sum(abs(v)*z for v,z in zip(weights,mx)) >= 1 << 63 else np.int64
        weights = np.array(weights,dtype=dt)
        vals = rows @ weights
        negs[j] += int(np.count_nonzero(vals < 0))
        if used.any():
            v = int(vals[used].min())
            mins[j] = v if mins[j] is None else min(mins[j],v)
        if base is not None:
            v = int((base @ weights).min())
            base_mins[j] = v if base_mins[j] is None else min(base_mins[j],v)
assert seed_checked and sum(census.values()) == 1 << q
print("binary vectors attaining quoted turn-1 G", matches)
print("binary Sturm (square-free degree,V(-inf),V(0))",dict(census))
print("orthant coefficient rows nonzero/total",(nz,3**q),
      "forms",forms,"nonzero minima",mins,"base minima",base_mins,
      "negative counts",negs,"certifies every multiplicity vector",
      not any(negs) and min(base_mins)>0,"seconds",round(monotonic()-start,2))
```
