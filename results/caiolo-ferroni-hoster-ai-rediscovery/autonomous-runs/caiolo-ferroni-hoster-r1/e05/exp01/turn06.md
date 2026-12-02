```python
from itertools import product, combinations_with_replacement, groupby
from functools import cache
from collections import defaultdict, Counter
from fractions import Fraction
from math import comb, prod
import numpy as np
import sympy as sp

# Complete the unfinished six-block, rank-17 certificate.
r, m, d = 17, 6, 8
qs = list(map(Fraction, "5/32768 5/1024 7/256 3/32 1/4 7/8 5".split()))
cut = (1,1,1,2,2,3)
example_a = (1,1,1,2,2,4)
example_n = (2,3,4,5,11,14)

def direct(n,a,k):
    # Independent evaluation of the original top column at a large integer.
    # A binomial transform on each axis counts extensions of each occupancy.
    R = sum(a)+k
    B = 1 << (R + (sum(n)**R).bit_length() + 1)
    A = [(-1)**j*sum(B**u for u in range(j+1)) for j in range(R+1)]
    dims = tuple(v+1 for v in n)
    ix = np.ogrid[tuple(slice(0,v) for v in dims)]
    e = sum(np.maximum(0,i-c) for i,c in zip(ix,a))
    flat = (e<k)
    saturated = np.ones(dims,dtype=bool)
    for i,c,b in zip(ix,a,n):
        saturated &= (i<c)|(i==b)
    rank = np.where(flat|saturated,sum(ix)-np.maximum(0,e-k),-1)
    levels = [rank==j for j in range(R+1)]
    P = np.zeros(dims,dtype=object)
    for j,L in enumerate(levels):
        P[L] = (-B)**(R-j)
    for j in range(R,0,-1):
        V = np.zeros(dims,dtype=object)
        V[levels[j]] = P[levels[j]]
        for i,b in enumerate(n):
            W = np.moveaxis(V,i,0)
            Z = W.copy()
            for s in range(b):
                for t in range(s+1,b+1):
                    Z[s] += comb(b-s,t-s)*W[t]
            V = np.moveaxis(Z,0,i)
        for u,L in enumerate(levels[:j]):
            P[L] -= A[j-u]*V[L]
    v = P[(0,)*len(n)]
    h = []
    for _ in range(R):
        v,c = divmod(v,B)
        h.append(c)
    assert v==0 and h==h[::-1] and h[0]>0
    g = []
    for i in range((R-1)//2+1):
        g.append(h[i]-sum(c*comb(R-1-2*j,i-j) for j,c in enumerate(g)))
    return h,g

h0,g0 = direct(example_n,example_a,r-sum(example_a))
print("Independent rank-17 example n,a,k:",example_n,example_a,r-sum(example_a),
      "gamma ascending",g0,flush=True)

def lin(terms):
    z = [0]
    for w,p in terms:
        if w:
            z.extend([0]*max(0,len(p)-len(z)))
            for i,c in enumerate(p):
                z[i] += w*c
    while len(z)>1 and z[-1]==0:
        z.pop()
    return tuple(z)

@cache
def mul(p,q):
    z = [0]*(len(p)+len(q)-1)
    for i,c in enumerate(p):
        for j,b in enumerate(q):
            z[i+j] += c*b
    return tuple(z)

U = [(1,),(1,)]
for j in range(2,r+1):
    U.append(lin([(1,U[-1]),(-1,(0,)+U[-2])]))
A = [lin([((-1)**j,p)]) for j,p in enumerate(U)]
F = [(1,)]
for j in range(1,r+1):
    F.append(lin((-comb(j,i),mul(F[i],A[j-i])) for i in range(j)))

def canon(bs):
    return tuple(sorted((1 if a==1 else n,a) for n,a in bs if a))

@cache
def upper(bs):
    if not bs:
        return (1,)
    R = sum(a for n,a in bs)
    choices = [[(j,comb(n,j),(n-j,a-j)) for j in range(min(n+1,a))]
               + [(a,1,(0,0))] for n,a in bs]
    terms = [((-1)**(R+1),U[R-1])]
    for v in product(*choices):
        j = sum(i for i,w,b in v)
        if 0<j<R:
            terms.append((-prod(w for i,w,b in v),
                          mul(A[j],upper(canon(b for i,w,b in v)))))
    return lin(terms)

@cache
def outside(O):
    indices = list(product(*(range(c) for c in O)))
    vals = {}
    umax = sum(O)-len(O)
    for n in indices:
        terms = [[] for _ in range(umax+1)]
        for s in product(*(range(v+1) for v in n)):
            bs = canon((v-h,c-h) for v,h,c in zip(n,s,O))
            terms[sum(s)].append((prod(comb(v,h) for v,h in zip(n,s)),upper(bs)))
        vals[n] = list(map(lin,terms))
    out = {}
    for p in indices:
        diff = [(n,(-1)**(sum(p)-sum(n))*prod(comb(i,v) for i,v in zip(p,n)))
                for n in product(*(range(i+1) for i in p))]
        out[p] = [lin((w,vals[n][u]) for n,w in diff) for u in range(umax+1)]
    return out

@cache
def bridge(b,u,j):
    return lin((-comb(u,h),mul(F[j+h],A[b+u-j-h])) for h in range(u+1))

@cache
def kernel(b,O,p,j):
    if not O:
        return lin([((-1)**(b-j+1),mul(F[j],U[b-j-1]))])
    return lin((1,mul(w,bridge(b,u,j))) for u,w in enumerate(outside(O)[p])
               if w!=(0,))

@cache
def axis(c,k,on):
    states = [(l,0) for l in range(1,k)]+[(k,h) for h in range(c+k)]
    rows = [tuple(comb(c+l,p-h) if 0<=p-h<=c+l else 0 for p in range(c+on*k))
            for l,h in states]
    uniq = list(dict.fromkeys(row for row in rows if any(row)))
    codes = np.array([uniq.index(row) if any(row) else -1 for row in rows])
    return uniq,codes

@cache
def state_group(length,mult):
    return np.array(list(combinations_with_replacement(range(length),mult)),
                    dtype=np.int16)

def queries(a,k):
    blocks = [state_group(c+2*k-1,len(list(gg))) for c,gg in groupby(a)]
    dims = list(map(len,blocks))
    X = np.concatenate([np.tile(np.repeat(v,prod(dims[i+1:]),axis=0),
                                (prod(dims[:i]),1))
                        for i,v in enumerate(blocks)],axis=1).T
    sl = np.minimum(X+1,k)
    valid = (sl.sum(axis=0)>k)&(np.maximum(0,X+1-k).sum(axis=0)<r)
    return X[:,valid],sl[:,valid]

def contract(T,matrices,codes):
    levels = []
    for M in reversed(matrices):
        par,back = np.unique(codes//len(M),return_inverse=True)
        levels.append((codes%len(M),back))
        codes = par
    V = T[None,...]
    for M,(rows,parents) in zip(matrices,reversed(levels)):
        new = np.empty((len(rows),)+V.shape[2:],dtype=object)
        for j,row in enumerate(M):
            take = np.flatnonzero(rows==j)
            if not len(take):
                continue
            tt = parents[take]
            z = None
            for p,w in enumerate(row):
                if w:
                    v = V[tt,p]
                    if w!=1:
                        v = w*v
                    if z is None:
                        z = v
                    else:
                        z += v
            new[take] = z
        V = new
    return V

def setup(a,k):
    N = sum(2*c+2*k-1 for c in a)
    bound = (1<<(r-1))*N**r*max(max(q.numerator,q.denominator) for q in qs)**d
    width = bound.bit_length()+3
    units = sum(1<<(width*i) for i in range(d+1))
    guard = units<<(width-1)
    digit = (1<<width)-1
    mono = []
    for j in range(d+1):
        col = [int(j==0)]+[(-1)**i*(-q.numerator)**j*q.denominator**(d-j)
                           for i,q in enumerate(qs,1)]+[int(j==d)]
        mono.append(sum(v<<(i*width) for i,v in enumerate(col)))
    @cache
    def pack(g):
        return sum(c*w for c,w in zip(g,mono))
    def lanes(z):
        return [(((z+guard)>>(i*width))&digit)-(1<<(width-1)) for i in range(d+1)]

    X,sl = queries(a,k)
    base = np.all(X<k,axis=0)
    Y = np.zeros(X.shape[1],dtype=object)
    groups = defaultdict(list)
    for mask in range(1,1<<m):
        I = [i for i in range(m) if mask>>i&1]
        ok = sl[I].sum(axis=0)>=k
        desc = []
        for i,c in enumerate(a):
            on = i in I
            M,mp = axis(c,k,on)
            z = mp[X[i]]
            if not on:
                ok &= z>=0
            desc.append((Fraction(len(M),len(M[0])),on,c,i,z))
        desc.sort(key=lambda t:t[:4])
        ix = np.flatnonzero(ok)
        if len(ix):
            code = np.zeros(len(ix),dtype=np.int64)
            for _,on,c,i,z in desc:
                code = code*len(axis(c,k,on)[0])+z[ix]
            groups[tuple((on,c) for _,on,c,i,z in desc)].append((ix,code))
    for roles,cases in groups.items():
        I = [i for i,(on,c) in enumerate(roles) if on]
        O = [i for i,(on,c) in enumerate(roles) if not on]
        ac = tuple(c for on,c in roles)
        oc = tuple(ac[i] for i in O)
        b = k+sum(ac[i] for i in I)
        M = [axis(c,k,on)[0] for on,c in roles]
        T = np.zeros(tuple(len(mat[0]) for mat in M),dtype=object)
        low = [(p,sum(p)) for p in product(*(range(ac[i]+k) for i in I))
               if sum(max(0,j-ac[i]) for i,j in zip(I,p))<k]
        idx = [0]*m
        for po in product(*(range(c) for c in oc)):
            v = [pack(kernel(b,oc,po,j)) for j in range(b)]
            for i,j in zip(O,po):
                idx[i] = j
            for p,h in low:
                for i,j in zip(I,p):
                    idx[i] = j
                T[tuple(idx)] = v[h]
        codes = np.unique(np.concatenate([c for ix,c in cases]))
        vz = contract(T,M,codes)
        for ix,c in cases:
            Y[ix] += vz[np.searchsorted(codes,c)]
    pack.cache_clear()
    return X,Y,base,guard,units,pack,lanes

profiles = [a for a in combinations_with_replacement(range(1,12),6) if sum(a)<r]
assert sum(a<=cut for a in profiles)==38
remaining = [a for a in profiles if a>cut]
cells = tests = failed = 0
mins = None
for a in remaining:
    k = r-sum(a)
    X,Y,base,guard,units,pack,lanes = setup(a,k)
    if a==example_a:
        lookup = dict(zip(map(tuple,X.T.tolist()),Y))
        choices = []
        for n,c in zip(example_n,a):
            l = n-c
            choices.append([(l-1,1)] if l<k else
                           [(k-1+h,comb(l-k,h)) for h in range(min(l-k,c+k-1)+1)])
        z = 0
        for path in product(*choices):
            key = tuple(h for _,gg in groupby(zip(a,path),key=lambda p:p[0])
                        for h in sorted(i for c,(i,w) in gg))
            z += prod(w for i,w in path)*lookup[key]
        assert z==pack(tuple(g0))
        print("Two-tail reconstruction agrees; signed separator values",lanes(z),flush=True)
    marked = Y+guard
    marked[base] = marked[base]-units
    bad = np.flatnonzero((marked&guard)!=guard)
    if len(bad):
        failed += 1
        print("Separator certificate miss (not a counterexample)",a,k,
              X[:,bad[0]].tolist(),lanes(Y[bad[0]]),flush=True)
        for idx in bad[base[bad]]:
            n = tuple(c+int(j)+1 for c,j in zip(a,X[:,idx]))
            h,g = direct(n,a,k)
            x = sp.Symbol("x")
            H = sp.Poly.from_list(h[::-1],x,domain=sp.QQ)
            factors = []
            def var(seq):
                s = [sp.sign(v) for v in seq if v]
                return sum(i!=j for i,j in zip(s,s[1:]))
            for f,mult in H.sqf_list()[1]:
                S = f.sturm()
                V = (var([p.LC()*(-1)**p.degree() for p in S]),
                     var([p.eval(0) for p in S]),var([p.LC() for p in S]))
                factors.append((f.as_expr(),mult,V))
            if sum(mult*(V[0]-V[1]) for f,mult,V in factors)<H.degree():
                print("COUNTEREXAMPLE n,a,k",n,a,k,"H ascending",h,"sqf/Sturm",factors)
                raise SystemExit
    for z in Y[base]:
        v = lanes(z)
        mins = v if mins is None else list(map(min,mins,v))
    cells += int(base.sum())
    tests += len(Y)

print("Rank 17 six-block suffix: profiles, cells, coefficient vectors, misses:",
      len(remaining),cells,tests,failed)
print("Suffix minimum base margins:",mins)
print("Rank 17 six-block combined: profiles, cells, coefficient vectors, misses:",
      len(profiles),157815+cells,5290344+tests,failed)
counts = Counter()
for R in range(9,18):
    for M in range(3,7):
        counts[R,M] = sum(sum(a)<R for a in
                          combinations_with_replacement(range(1,R-M+1),M))
print("All capacity/k profiles by increasing rank, columns m=3,4,5,6:",
      [[counts[R,M] for M in range(3,7)] for R in range(9,18)])
print("Total capacity/k profiles:",sum(counts.values()))
```
