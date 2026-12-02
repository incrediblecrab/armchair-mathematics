```python
from itertools import product, combinations_with_replacement, groupby
from functools import cache
from collections import defaultdict
from fractions import Fraction
from math import comb, prod
from time import monotonic
import numpy as np

start = monotonic()
seps = {
    9:"1/64 3/16 3/2", 10:"5/512 3/32 1/2", 11:"5/1024 7/128 5/16 2",
    12:"5/2048 5/128 3/16 7/8", 13:"3/2048 3/128 1/8 7/16 3",
    14:"7/8192 1/64 5/64 5/16 5/4", 15:"1/2048 3/256 7/128 3/16 5/8 7/2",
    16:"1/4096 7/1024 5/128 1/8 7/16 3/2",
    17:"5/32768 5/1024 7/256 3/32 1/4 7/8 5"}

def lin(terms):
    z = [0]
    for w,p in terms:
        if w:
            if len(z)<len(p):
                z.extend([0]*(len(p)-len(z)))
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
def outside(O):
    indices = list(product(*(range(a) for a in O)))
    vals = {}
    umax = sum(O)-len(O)
    for n in indices:
        terms = [[] for _ in range(umax+1)]
        for s in product(*(range(v+1) for v in n)):
            bs = canonical((v-j,a-j) for v,j,a in zip(n,s,O))
            terms[sum(s)].append((prod(comb(v,j) for v,j in zip(n,s)),upper(bs)))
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
def axis(a,k,on):
    states = [(l,0) for l in range(1,k)]+[(k,h) for h in range(a+k)]
    pmax = a+on*k
    rows = [tuple(comb(a+l,p-h) if 0<=p-h<=a+l else 0 for p in range(pmax))
            for l,h in states]
    uniq = list(dict.fromkeys(row for row in rows if any(row)))
    codes = np.array([uniq.index(row) if any(row) else -1 for row in rows])
    return uniq,codes

@cache
def state_group(length,m):
    return np.array(list(combinations_with_replacement(range(length),m)),dtype=np.int16)

def queries(a,k):
    blocks = [state_group(c+2*k-1,len(list(gg))) for c,gg in groupby(a)]
    dims = list(map(len,blocks))
    X = np.concatenate([np.tile(np.repeat(v,prod(dims[i+1:]),axis=0),
                                (prod(dims[:i]),1))
                        for i,v in enumerate(blocks)],axis=1).T
    sl = np.minimum(X+1,k)
    # Every mask term has total binomial degree at most r-1:
    # full coordinates use sum p_i <= k-1+sum a_i, and the others p_i<a_i.
    valid = (sl.sum(axis=0)>k)&(np.maximum(0,X+1-k).sum(axis=0)<sum(a)+k)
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
    r,m = k+sum(a),len(a)
    d = (r-1)//2
    qs = list(map(Fraction,seps[r].split()))
    N = sum(2*c+2*k-1 for c in a)
    D = min(r-1,sum(c+k-1 for c in a))
    bound = (1<<D)*N**r*max(max(q.numerator,q.denominator) for q in qs)**d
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

def misses(a,k,X,Y,base,guard,units,lanes):
    # Keep arithmetic on Python integers, including the unit decrement.
    marked = Y+guard
    marked[base] = marked[base]-units
    bad = np.flatnonzero((marked&guard)!=guard)
    if not len(bad):
        return 0
    j = int(bad[0])
    print("Grid miss",a,k,X[:,j].tolist(),"base",bool(base[j]),lanes(Y[j]),flush=True)
    for j in bad[base[bad]]:
        import sympy as sp
        r = sum(a)+k
        d = (r-1)//2
        v = lanes(Y[j])
        pts = [Fraction(0)]+[-Fraction(s) for s in seps[r].split()]
        t,x = sp.symbols("t x")
        parts = [(q,sp.Rational((-1)**i*v[i],q.denominator**d)-v[-1]*q**d)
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

for m,r in ([(4,r) for r in range(9,18)]+
            [(m,r) for r in range(9,18) for m in (5,6)]):
    elapsed = monotonic()
    profiles = cells = coefficients = failed = 0
    mins = None
    for a in combinations_with_replacement(range(1,r-m+1),m):
        k = r-sum(a)
        if k<=0:
            continue
        X,Y,base,guard,units,pack,lanes = setup(a,k)
        failed += misses(a,k,X,Y,base,guard,units,lanes)
        for z in Y[base]:
            v = lanes(z)
            mins = v if mins is None else list(map(min,mins,v))
        profiles += 1
        cells += int(base.sum())
        coefficients += len(Y)
        if monotonic()-start>255:
            print("Partial m,r",m,r,"profiles",profiles,"last a",a,"misses",failed,
                  "cells",cells,"coefficient tests",coefficients,flush=True)
            raise SystemExit
    print("m,r",m,r,"profiles",profiles,"size cells",cells,"coefficient tests",coefficients,
          "misses",failed,"base margins",mins,"seconds",round(monotonic()-elapsed,2),flush=True)
```
