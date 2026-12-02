```python
from math import comb, inf
from functools import cache
from fractions import Fraction
from time import monotonic
import numpy as np

def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def spread(f, p, d, w):
    for i, a in enumerate(p):
        a *= w
        for j in range(i, i+d+1):
            f[j] += a

@cache
def B(j):
    if not j:
        return (1,)
    f = [0]*(j+1)
    for i in range(j):
        spread(f, B(i), j-i, (-1)**(j-i+1)*C(j,i))
    return tuple(f)

@cache
def sat(k,b,i):
    # Coefficient of binom(s,i) in (A^{-1})_{0,top}
    # on L(U_{k,s}) times the rank-b Boolean lattice.
    f = [0]*(k+b+1)
    for j in range(b+1):
        gap = k+b-i-j
        spread(f,B(i+j),gap,(-1)**(gap+1)*C(b,j))
        if j<b:
            spread(f,sat(k,j,i),b-j,(-1)**(b-j+1)*C(b,j))
    return tuple(f)

@cache
def T(r,j,p):
    h = [0]*r
    spread(h,p,r-j-1,(-1)**(r-j+1))
    assert h == h[::-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(c*C(r-1-2*l,i-l) for l,c in enumerate(g)))
    return tuple(g)

def diffs(col):
    first = []
    while col:
        first.append(col[0])
        col = [q-p for p,q in zip(col,col[1:])]
    return first

def controls(r):
    m, d = r-1, (r-1)//2
    D = 2*m
    basic = [np.array(T(r,j,B(j)),dtype=object) for j in range(r)]
    def mix(ws, ps):
        return sum((w*p for w,p in zip(ws,ps) if w), np.zeros(d+1,dtype=object))
    def uval(n):
        return mix([C(n,j) for j in range(r)],basic)
    u = [uval(r+2+t) for t in range(D+1)]
    for i,p in enumerate(diffs(u[:r])):
        if any(p):
            yield (0,i,0),tuple(p)
    for k in range(1,r):
        rowbasis = []
        for b in range(r-k):
            rowbasis.append([np.array(T(r,k+b,sat(k,b,i)),dtype=object)
                             if i<k else -basic[i+b] for i in range(r-b)])
        def row(s):
            sc = [C(s,i) for i in range(r)]
            return [mix(sc,terms) for terms in rowbasis]
        def value(s,o,uval,rows):
            count = sum(C(s,j)*C(o,m-j) for j in range(k,r))
            delta = mix([C(o,b) for b in range(r-k)],rows)
            return count*uval + C(s+o,m)*delta
        tab = []
        for a in range(D+1):
            s = k+1+a
            rs = row(s)
            tab.append(diffs([value(s,r-k+1+b,u[a+b],rs) for b in range(D-a+1)]))
        check = np.zeros(d+1,dtype=object)
        au,bv = 2*D+3,D+5
        for j in range(D+1):
            for i,p in enumerate(diffs([rw[j] for rw in tab[:D-j+1]])):
                if any(p):
                    check += C(au,i)*C(bv,j)*p
                    yield (k,i,j),tuple(p)
        s,o = k+1+au,r-k+1+bv
        assert np.array_equal(check,value(s,o,uval(s+o),row(s)))

def integer_eval(p,z):
    a,b = z.numerator,z.denominator
    v,scale = p[-1],1
    for c in reversed(p[:-1]):
        scale *= b
        v = v*a+c*scale
    return v

def sep_test(r):
    polys = dict(controls(r))
    d = (r-1)//2
    ends = {}
    for key,p in polys.items():
        if min(p)<0:
            return ("negative coefficient",key,p)
        if key[1:]==(0,0) and min(p[0],p[-1])<=0:
            return ("zero endpoint at origin",key,p)
        ab = (p[0]==0,p[-1]==0)
        ends[ab] = ends.get(ab,0)+1
    lo,hi = [0.]*(d-1),[inf]*(d-1)
    lok,hik = [None]*(d-1),[None]*(d-1)
    def constrain(key):
        p = polys[key]
        i = next(i for i,c in enumerate(p) if c)
        j = max(t for t,c in enumerate(p) if c)
        a = max(p)
        roots = np.roots([c/a for c in reversed(p[i:j+1])])
        if any(abs(q.imag)>1e-8*(1+abs(q.real)) or q.real>=0 for q in roots):
            return ("nonreal numerical proposal",key,p)
        vals = [0.]*i+sorted(-roots.real)+[inf]*(d-j)
        for t in range(d-1):
            if vals[t]>lo[t]:
                lo[t],lok[t] = vals[t],key
            if vals[t+1]<hi[t]:
                hi[t],hik[t] = vals[t+1],key
            if lo[t]>=hi[t]:
                return ("gap obstruction proposal",t+1,lok[t],hik[t],lo[t],hi[t])
    err = constrain((0,0,0))
    if err:
        return err
    for iteration in range(100):
        sep = []
        for l,h in zip(lo,hi):
            for e in range(100):
                den = 2**e
                num = int(l*den)+1
                if num<h*den:
                    sep.append(Fraction(-num,den))
                    break
            else:
                return ("dyadic proposal failed",l,h)
        misses = []
        margins = [None]*len(sep)
        for key,p in polys.items():
            vals = [(-1)**i*integer_eval(p,z) for i,z in enumerate(sep,1)]
            for j,v in enumerate(vals):
                if margins[j] is None or v<margins[j]:
                    margins[j]=v
            if any(v<=0 for v in vals):
                misses.append(key)
        if not misses:
            return ("CERTIFIED",len(polys),[str(z) for z in sep],
                    "weak-end counts",ends,"min internal signed numerators",margins)
        # Exact signs reject the proposal; only offending polynomials are
        # needed to tighten numerical bounds for the next exact sign check.
        for key in misses[::max(1,len(misses)//64)]:
            err = constrain(key)
            if err:
                return err
    return ("separator iteration limit",)

start = monotonic()
for r in range(3,31):
    result = sep_test(r)
    print("r",r,*result,flush=True)
    T.cache_clear()
    if monotonic()-start > 219:
        print("stopping after completed rank",r,flush=True)
        break
```
