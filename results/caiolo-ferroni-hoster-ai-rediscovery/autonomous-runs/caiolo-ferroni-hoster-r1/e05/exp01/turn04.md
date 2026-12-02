```python
from itertools import product, combinations_with_replacement, groupby
from functools import cache
from math import comb, prod
from fractions import Fraction
from time import monotonic
from collections import defaultdict
import numpy as np
import sympy as sp

# Extend the all-sizes certificate to four blocks. Compress permutations of
# equal capacities and do the separator tests inside the tensor calculation.
start = monotonic()
mags = {
 9:"1/64 3/16 3/2",10:"5/512 3/32 1/2",11:"5/1024 7/128 5/16 2",
 12:"5/2048 5/128 3/16 7/8",13:"3/2048 3/128 1/8 7/16 3",
 14:"7/8192 1/64 5/64 5/16 5/4",15:"1/2048 3/256 7/128 3/16 5/8 7/2",
 16:"1/4096 7/1024 5/128 1/8 7/16 3/2",
 17:"5/32768 5/1024 7/256 3/32 1/4 7/8 5"}

def lin(terms):
    out = [0]
    for w,p in terms:
        if w:
            if len(out)<len(p):
                out.extend([0]*(len(p)-len(out)))
            for i,c in enumerate(p):
                out[i] += w*c
    while len(out)>1 and out[-1]==0:
        out.pop()
    return tuple(out)

@cache
def mul(p,q):
    out = [0]*(len(p)+len(q)-1)
    for i,c in enumerate(p):
        for j,b in enumerate(q):
            out[i+j] += c*b
    return tuple(out)

U = [(1,),(1,)]
for d in range(2,18):
    U.append(lin([(1,U[-1]),(-1,(0,)+U[-2])]))
A = [lin([((-1)**d,u)]) for d,u in enumerate(U)]
F = [(1,)]
for d in range(1,18):
    F.append(lin((-comb(d,j),mul(F[j],A[d-j])) for j in range(d)))

def canonical(bs):
    return tuple(sorted((1 if a==1 else n,a) for n,a in bs if a))

@cache
def upper(bs):
    if not bs:
        return (1,)
    r = sum(a for n,a in bs)
    choices = [[(j,comb(n,j),(n-j,a-j)) for j in range(min(n+1,a))]
               + [(a,1,(0,0))] for n,a in bs]
    terms = [((-1)**(r+1),U[r-1])]
    for v in product(*choices):
        d = sum(j for j,w,b in v)
        if 0<d<r:
            terms.append((-prod(w for j,w,b in v),
                          mul(A[d],upper(canonical(b for j,w,b in v)))))
    return lin(terms)

@cache
def weights(O):
    # Binomial-basis coefficients of the outside contribution; the last
    # proper subset in block i has size at most O[i]-1.
    idx = list(product(*(range(a) for a in O)))
    vals = {}
    umax = sum(O)-len(O)
    for n in idx:
        terms = [[] for _ in range(umax+1)]
        for s in product(*(range(v+1) for v in n)):
            bs = canonical((v-j,a-j) for v,j,a in zip(n,s,O))
            terms[sum(s)].append((prod(comb(v,j) for v,j in zip(n,s)),upper(bs)))
        vals[n] = list(map(lin,terms))
    out = {}
    for p in idx:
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
    return lin((1,mul(w,bridge(b,u,j))) for u,w in enumerate(weights(O)[p])
               if w!=(0,))

@cache
def axis(a,k,inside):
    states = [(l,0) for l in range(1,k)]+[(k,h) for h in range(a+k)]
    lens = a+inside*k
    rows = [tuple(comb(a+l,p-h) if 0<=p-h<=a+l else 0 for p in range(lens))
            for l,h in states]
    uniq = list(dict.fromkeys(row for row in rows if any(row)))
    codes = np.array([uniq.index(row) if any(row) else -1 for row in rows])
    return states,uniq,codes

def queries(a,k):
    blocks = []
    for c,gg in groupby(a):
        m = len(list(gg))
        blocks.append(np.array(list(combinations_with_replacement(
            range(c+2*k-1),m)),dtype=np.int16))
    dims = [len(v) for v in blocks]
    return np.concatenate([np.tile(np.repeat(v,prod(dims[i+1:]),axis=0),
                                   (prod(dims[:i]),1))
                           for i,v in enumerate(blocks)],axis=1).T

def contract(T,matrices,codes):
    # Sparse set of requested output tuples, dense uncontracted input axes.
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
    r,m = k+sum(a),len(a)
    d = (r-1)//2
    qs = [Fraction(s) for s in mags[r].split()]
    # H's gamma entries count disjoint classes of maximal chains. Each
    # sampled matroid has at most N^r chains and the mixed difference has
    # absolute coefficient sum at most 2^D. This bounds every output lane.
    N = sum(2*c+2*k-1 for c in a)
    D = sum(c+k-1 for c in a)
    bound = (1<<D)*N**r*max(max(q.numerator,q.denominator) for q in qs)**d
    width = bound.bit_length()+3
    maskbits = (1<<width)-1
    units = sum(1<<(width*i) for i in range(d+1))
    guard = units<<(width-1)
    mono = []
    for j in range(d+1):
        col = [int(j==0)]+[(-1)**i*(-q.numerator)**j*q.denominator**(d-j)
                           for i,q in enumerate(qs,1)]+[int(j==d)]
        mono.append(sum(v<<(i*width) for i,v in enumerate(col)))
    def pack(g):
        return sum(c*w for c,w in zip(g,mono))
    def lanes(z):
        return [(((z+guard)>>(i*width))&maskbits)-(1<<(width-1))
                for i in range(d+1)]
    X = queries(a,k)
    sl = np.minimum(X+1,k)
    valid = sl.sum(axis=0)>k
    X,sl = X[:,valid],sl[:,valid]
    base = np.all(X<k,axis=0)
    Y = np.zeros(X.shape[1],dtype=object)
    groups = defaultdict(list)
    for mask in range(1,1<<m):
        I = [i for i in range(m) if mask>>i&1]
        ok = sl[I].sum(axis=0)>=k
        desc = []
        for i,c in enumerate(a):
            on = i in I
            ss,M,mp = axis(c,k,on)
            z = mp[X[i]]
            if not on:
                ok &= z>=0
            desc.append((Fraction(len(M),len(M[0])),on,c,i,z))
        desc.sort(key=lambda t:t[:4])
        ix = np.flatnonzero(ok)
        if len(ix):
            code = np.zeros(len(ix),dtype=np.int64)
            for _,on,c,i,z in desc:
                code = code*len(axis(c,k,on)[1])+z[ix]
            groups[tuple((on,c) for _,on,c,i,z in desc)].append((ix,code))
    for roles,cases in groups.items():
        I = [i for i,(on,c) in enumerate(roles) if on]
        O = [i for i,(on,c) in enumerate(roles) if not on]
        ac = tuple(c for on,c in roles)
        oc = tuple(ac[i] for i in O)
        b = k+sum(ac[i] for i in I)
        M = [axis(c,k,on)[1] for on,c in roles]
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
    return X,Y,base,guard,units,pack,lanes

def cert_failure(r,a,k,X,Y,base,guard,units,lanes):
    bad = np.flatnonzero(((Y+guard-base.astype(int)*units)&guard)!=guard)
    if not len(bad):
        return 0
    j = int(bad[0])
    print("Miss",a,k,X[:,j].tolist(),"is base",bool(base[j]),
          "signed values",lanes(Y[j]),flush=True)
    for j in bad[base[bad]]:
        v = lanes(Y[j])
        pts = [0]+[-Fraction(s) for s in mags[r].split()]
        d = (r-1)//2
        t,x = sp.symbols("t x")
        parts = [(q,sp.Rational((-1)**i*v[i],Fraction(q).denominator**d)-v[-1]*q**d)
                 for i,q in enumerate(pts)]
        g = sp.Poly(sp.interpolate(parts,t)+v[-1]*t**d,t)
        H = sp.Poly(sum(c*x**h*(1+x)**(r-1-2*h) for (h,),c in g.terms()),x)
        out = []
        def var(vals):
            s = [sp.sign(w) for w in vals if w]
            return sum(z!=w for z,w in zip(s,s[1:]))
        for f,e in H.sqf_list()[1]:
            chain = f.sturm()
            V = [var([z.LC()*(-1)**z.degree() for z in chain]),
                 var([z.eval(0) for z in chain]),var([z.LC() for z in chain])]
            out.append((f.as_expr(),e,V))
        if sum(e*(v[0]-v[1]) for f,e,v in out)!=r-1:
            n = tuple(c+int(h)+1 for c,h in zip(a,X[:,j]))
            print("COUNTEREXAMPLE n,a,k",n,a,k,"H",H.as_expr(),"sqf/Sturm",out,flush=True)
            raise SystemExit
    return 1

a0,k0,n0 = (1,2,2,3),5,(3,6,9,13)
X,Y,base,guard,units,pack,lanes = setup(a0,k0)
lookup = dict(zip(map(tuple,X.T.tolist()),Y))
paths = []
for c,n in zip(a0,n0):
    l = n-c
    paths.append([(l-1,1)] if l<k0 else
                 [(k0-1+h,comb(l-k0,h)) for h in range(min(c+k0-1,l-k0)+1)])
z = 0
for path in product(*paths):
    s = [i for i,w in path]
    s[1:3] = sorted(s[1:3])
    z += prod(w for i,w in path)*lookup[tuple(s)]
assert z == pack((49280880,243693941385,29792253964646,556436312854215,
                  2349080665389696,2140975908146795,201726992155124))
print("Packed gamma-kernel cross-check passed",flush=True)

for m,r in [(4,r) for r in range(9,18)]+[(m,r) for r in range(9,14) for m in (5,6)]:
    elapsed = monotonic()
    profiles = cells = coefficients = misses = 0
    mins = None
    for a in combinations_with_replacement(range(1,r-m+1),m):
        k = r-sum(a)
        if k<=0:
            continue
        X,Y,base,guard,units,pack,lanes = setup(a,k)
        misses += cert_failure(r,a,k,X,Y,base,guard,units,lanes)
        for z in Y[base]:
            v = lanes(z)
            mins = v if mins is None else list(map(min,mins,v))
        profiles += 1
        cells += int(base.sum())
        coefficients += len(Y)
        if monotonic()-start>267:
            print("Partial",m,r,profiles,"last a",a,"misses",misses,flush=True)
            raise SystemExit
    print("m,r",m,r,"all profiles",profiles,"size cells modulo symmetry",cells,
          "Newton coefficients including zeros",coefficients,"misses",misses,
          "base margins",mins,"seconds",round(monotonic()-elapsed,2),flush=True)
```
