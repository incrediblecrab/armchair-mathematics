```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, floor, log2, sqrt
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Cover every restriction of four pairwise skew lines over the three
# priority fields, allowing all four support sizes to vary independently.
N = 48
C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]
X = 1 << ((factorial(N) << N).bit_length()+2)
V = [(-X)**i for i in range(N+1)]
D = [(-1)**i*((X**(i+1)-1)//(X-1)) for i in range(N+1)]

@cache
def rank(a,b,c):
    return min(4,min(3,min(2,a)+b)+c)

@cache
def hh(a,b,c):
    r = rank(a,b,c)
    if ((a and rank(a-1,b,c)<r) or (b and rank(a,b-1,c)<r)
        or (c and rank(a,b,c-1)<r)):
        return None
    t = a+b+c-r
    z = [0]*(t+1)
    for i,bi in enumerate(C[a]):
        for j,bj in enumerate(C[b]):
            mult = bi*bj
            for k in range(c+1-(i==a and j==b)):
                h = hh(i,j,k)
                if h is not None:
                    z[t-i-j-k+rank(i,j,k)] += mult*C[c][k]*h
    return V[t]-sum(d*u for d,u in zip(D,z) if u)

@cache
def nested(n,l,p):
    h = hh(l,p-l,n-p)
    d = n-5
    co = []
    for _ in range(d+1):
        h,v = divmod(h,X)
        co.append(v)
    assert h==0 and co==co[::-1]
    g = []
    for i in range(d//2+1):
        g.append(co[i]-sum(v*C[d-2*j][i-j] for j,v in enumerate(g)))
    return tuple(g)

@cache
def scale(n):
    return factorial(n)**3

@cache
def weight(n,l,p):
    f = Counter()
    f[l,p] += 1
    f[2,p] += comb(p,2)-comb(l,2)
    f[l,l+1] += n-p
    f[2,l+1] += l*(n-p)
    f[2,3] += 3*(comb(n,3)-comb(p,3)-(n-p)*comb(l,2))
    diag = f.pop((l,p))
    g = [scale(n)*u for u in nested(n,l,p)]
    for (i,j),m in f.items():
        if m:
            for k,u in enumerate(weight(n,i,j)):
                g[k] -= m*u
    assert all(v%diag==0 for v in g)
    return tuple(v//diag for v in g)

def ev(g,c):
    a,b = c
    return sum(v*(-a)**i*b**(len(g)-1-i) for i,v in enumerate(g))

@cache
def separators(n):
    g = nested(n,2,3)
    roots = np.roots(np.array(g[::-1],dtype=float))
    assert all(z.real<0 and abs(z.imag)<1e-10 for z in roots)
    mags = sorted(-z.real for z in roots)
    cuts = [(0,1)]
    for lo,hi in zip(mags,mags[1:]):
        z = sqrt(lo*hi)
        den = 1 << max(0,12-floor(log2(z)))
        f = Fraction(round(z*den),den)
        cuts.append((f.numerator,f.denominator))
    cuts.append((1,0))
    u = [(-1)**i*scale(n)*ev(g,c) for i,c in enumerate(cuts)]
    assert len(cuts)==len(g) and min(u)>0
    return cuts,u

@cache
def cutweight(n,l,p):
    g = weight(n,l,p)
    return tuple((-1)**i*ev(g,c) for i,c in enumerate(separators(n)[0]))

arms = tuple(range(4))
trip = [tuple(j for j in arms if j!=i) for i in arms]
def relax(s):
    n = sum(s)
    rhs = {}
    for i in arms:
        for j in trip[i]:
            rhs['out',i,j] = s[j]
            rhs['touch',i,j] = 0
        rhs['four',i] = rhs['lp',i] = 0
        a,b,c = trip[i]
        rhs['triple',i] = s[a]*s[b]*s[c]
    row = {k:i for i,k in enumerate(rhs)}
    cols,ubs,objs = [],[],[]
    nc = len(separators(n)[0])
    def add(v,f,ub):
        cols.append([(row[k],h) for k,h in v.items() if h])
        ubs.append(ub)
        o = [0]*nc
        for (l,p),m in f.items():
            if m:
                for k,z in enumerate(cutweight(n,l,p)):
                    o[k] += m*z
        objs.append(o)
    for j in arms:
        v = {('touch',i,j):-1 for i in trip[j]}
        v['lp',j] = -s[j]
        v['triple',j] = 1
        add(v,{},min(s[i] for i in trip[j]))
    v = {('four',i):-1 for i in arms}
    v.update({('triple',i):1 for i in arms})
    add(v,{},min(s))
    for i in arms:
        for h in (1,2,3):
            for J in combinations(trip[i],h):
                p = s[i]+h
                cnt = [s[i] if j==i else int(j in J) for j in arms]
                pairs = list(combinations(J,2))
                # L is the list of missing-arm indices of the strict
                # three-point transversal lines in this plane.
                types = []
                for size in range(len(pairs)+1):
                    for B in combinations(pairs,size):
                        L = [6-i-j-k for j,k in B]
                        types.append((L,False))
                if h==3:
                    types.extend([([i],False),([],True)])
                for L,four in types:
                    v = {('out',i,j):1 for j in J}
                    if four:
                        v['four',i] = 1
                    for j in arms:
                        if j in L:
                            if i!=j:
                                v['touch',i,j] = 1
                            v['lp',j] = cnt[j]
                        a,b,c = trip[j]
                        v['triple',j] = cnt[a]*cnt[b]*cnt[c]-int(four or j in L)
                    f = Counter()
                    f[s[i],p] += 1
                    f[3,p] += len(L)
                    f[4,p] += int(four)
                    f[2,p] += comb(p,2)-comb(s[i],2)-3*len(L)-6*int(four)
                    assert min(f.values())>=0
                    add(v,f,min(s[j] for j in J))
    for j in arms:
        add({('triple',j):1},{(2,3):3},rhs['triple',j])
    add({('triple',j):1 for j in arms},{(2,4):6},min(rhs['triple',j] for j in arms))
    for i in arms:
        v = {('triple',j):1 for j in trip[i]}
        v['lp',i] = 1
        add(v,{(2,4):3,(3,4):1},s[i]*min(s[j] for j in trip[i]))
    A = np.zeros((len(rhs),len(cols)))
    for k,col in enumerate(cols):
        for j,v in col:
            A[j,k] = v
    return list(rhs.values()),cols,A,ubs,list(zip(*objs))

def check(s):
    b,cols,A,ub,objs = relax(s)
    cuts,uniform = separators(sum(s))
    bounds = [(0,h) for h in ub]
    ratios = []
    den = 10**10
    for i,(obj,U) in enumerate(zip(objs,uniform)):
        res = linprog([v/U for v in obj],A_eq=A,b_eq=b,bounds=bounds,method="highs")
        assert res.success,res.message
        y = [round(float(z)*den) for z in res.eqlin.marginals]
        low = U*sum(a*z for a,z in zip(b,y))
        for v,h,col in zip(obj,ub,cols):
            slack = den*v-U*sum(a*y[j] for j,a in col)
            if slack<0:
                low += h*slack
        ratios.append(Fraction(low,den*U))
    i = min(range(len(cuts)),key=ratios.__getitem__)
    return sum(z>0 for z in ratios),len(cuts),(ratios[i],s,cuts[i])

start = monotonic()
passed = signs = required = 0
worst = None
fail = []
for m in range(3,13):
    for abc in combinations_with_replacement(range(3,m+1),3):
        s = abc+(m,)
        ok,total,record = check(s)
        passed += (ok==total)
        signs += ok
        required += total
        if worst is None or record<worst:
            worst = record
        if ok!=total:
            fail.append((s,record[2],str(record[0])))
    print("max arm",m,"certified profiles",passed,"strict cuts",signs,"/",required,
          "weakest",worst[1:],str(worst[0]),"elapsed",round(monotonic()-start),flush=True)
print("uncertified (not counterexamples):",len(fail),fail[:8])
```
