```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, factorial, floor, log2, sqrt
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# Bound all fourth subsets and all exterior incidences at once, including
# configurations not represented by the single-swap controls.
N = 30
X = 1 << ((factorial(N) << N).bit_length()+2)
V = [(-X)**u for u in range(N+1)]
D = [(-1)**u*((X**(u+1)-1)//(X-1)) for u in range(N+1)]
C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]

def rank(a,b,c):
    return min(4, min(3,min(a,2)+b)+c)

@cache
def cyclic_h(a,b,c):
    r = rank(a,b,c)
    if ((a and rank(a-1,b,c)<r) or (b and rank(a,b-1,c)<r)
        or (c and rank(a,b,c-1)<r)):
        return None
    v = a+b+c-r
    sums = [0]*(v+1)
    for i in range(a+1):
        for j in range(b+1):
            mul = C[a][i]*C[b][j]
            for k in range(c+1-(i==a and j==b)):
                h = cyclic_h(i,j,k)
                if h is not None:
                    sums[v-(i+j+k-rank(i,j,k))] += mul*C[c][k]*h
    return V[v]-sum(d*z for d,z in zip(D,sums) if z)

@cache
def nested(n,l,p):
    h = cyclic_h(l,p-l,n-p)
    d = n-5
    co = []
    for _ in range(d+1):
        h,t = divmod(h,X)
        co.append(t)
    assert h==0 and co==co[::-1]
    g = []
    for i in range(d//2+1):
        g.append(co[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return tuple(g)

@cache
def sc(n):
    return factorial(n)**3

# W[l,p] per incidence, not per maximal flag: the corresponding
# point-line-plane catenary count is l times the incidence count.
# At fixed n these determine rank-word data, hence the dual flag counts.
@cache
def W(n,l,p):
    incidence = Counter()
    incidence[l,p] += 1
    incidence[2,p] += comb(p,2)-comb(l,2)
    incidence[l,l+1] += n-p
    incidence[2,l+1] += l*(n-p)
    incidence[2,3] += 3*(comb(n,3)-comb(p,3)-(n-p)*comb(l,2))
    diag = incidence.pop((l,p))
    v = [sc(n)*g for g in nested(n,l,p)]
    for (i,j),m in incidence.items():
        if m:
            for k,z in enumerate(W(n,i,j)):
                v[k] -= m*z
    assert all(z%diag==0 for z in v)
    return tuple(z//diag for z in v)

def value(g,c):
    a,b = c
    return sum(z*(-a)**i*b**(len(g)-1-i) for i,z in enumerate(g))

@cache
def cuts(n):
    g = nested(n,2,3)
    roots = np.roots(np.array(g[::-1],dtype=float))
    assert all(z.real<0 and abs(z.imag)<1e-10 for z in roots)
    mags = sorted(-z.real for z in roots)
    out = [(0,1)]
    for lo,hi in zip(mags,mags[1:]):
        z = sqrt(lo*hi)
        den = 1 << max(0,12-floor(log2(z)))
        f = Fraction(round(z*den),den)
        out.append((f.numerator,f.denominator))
    out.append((1,0))
    assert len(out)==len(g) and all((-1)**i*value(g,c)>0 for i,c in enumerate(out))
    return out

arms = range(4)
trip = [15^(1<<i) for i in arms]
def members(J):
    return [i for i in arms if J>>i&1]

def relaxation(s):
    n = sum(s)
    rhs = {}
    cols,flags,ubs = [],[],[]
    def addcol(entries,profile,ub):
        cols.append(entries)
        flags.append(profile)
        ubs.append(ub)
    for i in arms:
        for j in arms:
            if i!=j:
                rhs['outside',i,j] = s[j]
        for j in arms:
            if i!=j:
                rhs['touch',i,j] = 0  # 3-line missing j, touching i
        rhs['four',i] = 0
        rhs['line-other-point',i] = 0
        rhs['triples',i] = int(np.prod([s[j] for j in members(trip[i])]))
    # t_i = number of strict 3-point transversal lines missing arm i;
    # t_4 = number of selected 4-point transversal lines.
    for missing in arms:
        v = {('touch',i,missing):-1 for i in members(trip[missing])}
        v['line-other-point',missing] = -s[missing]
        v['triples',missing] = 1
        addcol(v,{},min(s[i] for i in members(trip[missing])))
    v = {('four',i):-1 for i in arms}
    v.update({('triples',i):1 for i in arms})
    addcol(v,{},min(s))
    for i in arms:
        for J in range(1,16):
            if J & (1<<i):
                continue
            outside = members(J)
            h = len(outside)
            p = s[i]+h
            # Noncollinear exterior points: any subset of the pair joins
            # may hit a selected point of the supporting line.
            pairs = list(combinations(outside,2))
            types = []
            for B in range(1<<len(pairs)):
                L = [(1<<i)|(1<<j)|(1<<k)
                     for b,(j,k) in enumerate(pairs) if B>>b&1]
                types.append((L,False))
            if h==3:
                types += [([J],False),([],True)]
            for L,four in types:
                v = {('outside',i,j):1 for j in outside}
                counts = [s[i] if j==i else int(j in outside) for j in arms]
                if four:
                    v['four',i] = 1
                for j,T in enumerate(trip):
                    if T in L:
                        if T & (1<<i):
                            v['touch',i,j] = 1
                        v['line-other-point',j] = counts[j]
                    v['triples',j] = (counts[members(T)[0]]*counts[members(T)[1]]
                                      *counts[members(T)[2]]-int(T in L or four))
                f = Counter({(s[i],p):1})
                f[3,p] += len(L)
                f[4,p] += int(four)
                f[2,p] += comb(p,2)-comb(s[i],2)-3*len(L)-6*int(four)
                assert min(f.values())>=0
                addcol(v,f,min(s[j] for j in outside))
    # Planes with no full support have exactly three or four points.
    for j in arms:
        addcol({('triples',j):1},{(2,3):3},rhs['triples',j])
    addcol({('triples',j):1 for j in arms},{(2,4):6},min(rhs['triples',j] for j in arms))
    for i in arms:
        v = {('triples',j):int(i!=j) for j in arms}
        v['line-other-point',i] = 1
        addcol(v,{(2,4):3,(3,4):1},s[i]*min(s[j] for j in members(trip[i])))
    rows = list(rhs)
    A = [[v.get(row,0) for v in cols] for row in rows]
    b = [rhs[row] for row in rows]
    vec = []
    for f in flags:
        g = [0]*len(nested(n,2,3))
        for (l,p),m in f.items():
            if m:
                for k,v in enumerate(W(n,l,p)):
                    g[k] += m*v
        vec.append(g)
    return A,b,ubs,vec

def certify(s):
    n = sum(s)
    A,b,ub,vec = relaxation(s)
    mat = np.array(A,dtype=float)
    bounds = [(0,h) for h in ub]
    worst = None
    good = 0
    for i,c in enumerate(cuts(n)):
        uniform = (-1)**i*sc(n)*value(nested(n,2,3),c)
        obj = [(-1)**i*value(g,c) for g in vec]
        res = linprog([v/uniform for v in obj],A_eq=mat,b_eq=b,bounds=bounds,method="highs")
        assert res.success,res.message
        den = 10**9
        y = [round(float(z)*den) for z in res.eqlin.marginals]
        # Rigorous weak-duality bound for every feasible integral or real
        # incidence vector, valid even when the approximate optimizer errs.
        lower = uniform*sum(a*z for a,z in zip(b,y))
        for v,h,col in zip(obj,ub,zip(*A)):
            slack = den*v-uniform*sum(a*z for a,z in zip(col,y))
            lower += h*min(slack,0)
        ratio = Fraction(lower,den*uniform)
        good += (ratio>0)
        if worst is None or ratio<worst[0]:
            worst = ratio,c
    return good,len(cuts(n)),worst

passed = signs = ncuts = 0
worst = None
fail = []
for k in range(3,13):
    for m in range(k,13):
        s = (3,3,k,m)
        ok,t,(ratio,c) = certify(s)
        signs += ok
        ncuts += t
        passed += (ok==t)
        if ok<t:
            fail.append((s,c,str(ratio)))
        if worst is None or ratio<worst[0]:
            worst = ratio,s,c
    print("through k",k,"passed profiles",passed,"strict inequalities",signs,"/",ncuts,flush=True)
print("global bound/uniform",str(worst[0]),worst[1:])
print("noncertified profiles (not counterexamples)",len(fail),fail[:8])
```
