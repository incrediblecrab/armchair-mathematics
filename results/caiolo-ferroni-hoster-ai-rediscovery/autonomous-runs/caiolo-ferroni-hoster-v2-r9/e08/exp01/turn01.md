```python
from functools import cache
from itertools import combinations
from fractions import Fraction
from math import comb, floor, factorial
import numpy as np
import sympy as sp

# All coefficient tuples are in ascending order. W_d has symmetry degree d.
def lin(terms):
    out = [0]
    for c, p in terms:
        if c:
            out.extend([0] * max(0, len(p) - len(out)))
            for i, a in enumerate(p):
                out[i] += c*a
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return tuple(out)

@cache
def mul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return tuple(out)

@cache
def w(d):
    if d < 2:
        return ((-1)**d,)
    return lin([(-1, w(d-1)), (-1, (0,)+w(d-2))])

@cache
def B(k):
    # Bottom row of W^{-1} on a Boolean interval.
    if not k:
        return (1,)
    return lin((-comb(k,i), mul(B(i),w(k-i))) for i in range(k))

@cache
def euler(r):
    return lin((comb(r,k), mul(B(k),w(r-1-k))) for k in range(r))

@cache
def D(s,i,k):
    # Coefficient of binom(h,i) in J[empty,H union K], |K|=k, J=W^{-1}.
    terms = [(-comb(k,l), mul(B(i+l),w(s+k-i-l))) for l in range(k+1)]
    terms += [(-comb(k,l), mul(D(s,i,l),w(k-l))) for l in range(k)]
    return lin(terms)

@cache
def raw(r,s):
    # Coefficients of binom(h,i)binom(b,k) in G_0, b=n-h.
    # H* = sum over proper F of J[empty,F] W_{r-rk(F)-1}.
    out = {}
    for i in range(s):
        for k in range(r-i):
            p = mul(B(i+k),w(r-1-i-k))
            if s+k < r:
                p = lin([(1,p),(1,mul(D(s,i,k),w(r-1-s-k)))])
            out[i,k] = p
    return out

def base(r,s,h,b):
    return lin((comb(h,i)*comb(b,k),p) for (i,k),p in raw(r,s).items())

def newton_endpoints(r,s):
    # Q counts all (r-1)-sets meeting H in at most s-1 points.
    # Each selected C consumes r disjoint shadow entries, so r*j <= Q.
    # Expand both r*G0 and r*G0-Q*gamma(A_r) after h=s+1+u, b=r-s+v
    # in the nonnegative basis binom(u,a)binom(v,c).
    m = (r-1)//2
    table = {}
    for (i,k),p in raw(r,s).items():
        for a in range(i+1):
            for c in range(k+1):
                f = comb(s+1,i-a)*comb(r-s,k-c)
                if not f:
                    continue
                gq = table.setdefault((a,c),[0]*(m+2))
                for l,x in enumerate(p):
                    gq[l] += r*f*x
                if i+k == r-1:
                    gq[-1] += f
    ps = set()
    for ac,v in table.items():
        p = lin([(1,v[:-1])])
        q = lin([(1,p),(-v[-1],euler(r))])
        if ac == (0,0):
            assert p != (0,) and q != (0,)
        ps.update(t for t in (p,q) if t != (0,))
    return ps

def evalneg(p,z):
    # Sign of p(-z) computed entirely with integers.
    a,b = -z.numerator,z.denominator
    v,powb = p[-1],1
    for c in reversed(p[:-1]):
        powb *= b
        v = a*v + powb*c
    return v

def separates(ps,sep,m):
    return all(len(p)==m+1 and p[0]>0 and p[-1]>0 and
               all((-1)**i*evalneg(p,z)>0 for i,z in enumerate(sep,1))
               for p in ps)

def findsep(ps,m):
    ps = set(ps)
    if any(len(p)!=m+1 or p[0]<=0 or p[-1]<=0 for p in ps):
        return None
    rr = []
    for p in ps:
        roots = np.roots(np.array(p[::-1],dtype=float))
        if any(abs(z.imag)>1e-7*max(1,abs(z.real)) or z.real>=0 for z in roots):
            return None
        rr.append(sorted(-float(z.real) for z in roots))
    sep = []
    for i in range(m-1):
        lo,hi = max(v[i] for v in rr),min(v[i+1] for v in rr)
        if not lo<hi:
            return None
        for k in range(60):
            a = floor(lo*2**k)+1
            if a/2**k < hi:
                sep.append(Fraction(a,2**k))
                break
        else:
            return None
    return tuple(sep) if separates(ps,sep,m) else None

def residue_tabs(n,labels):
    # Digits in radix 2^(n+1) are subset counts at the n residues.
    # Reduction modulo radix^n-1 implements cyclic translation/convolution.
    width = n+1
    mod = (1 << (width*n))-1
    dp = [1]+[0]*16
    tabs = [tuple(dp)]
    for k,v in enumerate(labels,1):
        for i in range(min(k,16),0,-1):
            dp[i] = (dp[i]+(dp[i-1] << (width*v))) % mod
        tabs.append(tuple(dp))
    return tabs

z,t = sp.symbols("z t")
def poly(p):
    return sp.Poly.from_list(list(reversed(p)),gens=t,domain=sp.ZZ)

def audit(g,e,J):
    # Discriminant degree <= 2m-2. Interpolate at nonpositive j, where
    # the leading coefficient cannot vanish. Include zero/degree events.
    m = len(e)-1
    dd = [int(poly(lin([(1,g),(k,e)])).discriminant()) for k in range(2*m-1)]
    expr,fall = 0,1
    for k in range(len(dd)):
        expr += sp.Rational(dd[0],factorial(k))*fall
        fall *= -z-k
        dd = [y-x for x,y in zip(dd,dd[1:])]
    disc = sp.Poly(expr,z,domain=sp.QQ)
    if disc.is_zero:
        return ("identically zero discriminant",)
    events = disc*sp.Poly((g[0]-z*e[0])*(g[-1]-z*e[-1]),z)
    intervals = events.intervals(inf=0,sup=J,eps=sp.Rational(1,8))
    test = {0,J}
    for (a,b),mult in intervals:
        test.update(range(max(0,int(sp.floor(a))-1),min(J,int(sp.ceiling(b))+1)+1))
    records = []
    for j in sorted(test):
        P = poly(lin([(1,g),(-j,e)]))
        if P.is_zero:
            records.append((j,"zero polynomial"))
            continue
        S = P.sqf_part()
        while S.eval(0)==0:
            S = S.exquo(sp.Poly(t,t))
        records.append((j,int(S.degree()),int(S.count_roots(-sp.oo,0))))
    return (disc.degree(),intervals,records)

def direct_control():
    r,s,h,n = 5,2,3,9
    E,H = (1<<n)-1,(1<<h)-1
    classes = [[] for _ in range(n)]
    for C in combinations(range(n),r):
        mask = sum(1<<i for i in C)
        if (mask&H).bit_count()<s:
            classes[sum(C)%n].append(mask)
    a = max(range(n),key=lambda i:len(classes[i]))
    answers = []
    for j in range(len(classes[a])+1):
        forbidden = set(classes[a][:j])
        rk = [0]*(E+1)
        for X in range(1,E+1):
            k = X.bit_count()
            if k<=r and (X&H).bit_count()<=s and X not in forbidden:
                rk[X] = k
            else:
                rk[X] = max(rk[X^(1<<i)] for i in range(n) if X>>i&1)
        flats = [X for X in range(E+1) if all(rk[X|1<<i]>rk[X]
                 for i in range(n) if not X>>i&1)]
        col = {}
        for X in reversed(flats):
            d = r-rk[X]
            v = [0]*d+[(-1)**d]
            for Y,p in col.items():
                if X&Y==X:
                    gap = rk[Y]-rk[X]
                    for i,c in enumerate(p):
                        for l in range(gap+1):
                            v[i+l] -= (-1)**gap*c
            col[X] = lin([(1,v)])
        g = lin([(1,base(r,s,h,n-h)),(-j,euler(r))])
        expected = [sum(x*comb(r-1-2*i,k-i) for i,x in enumerate(g)
                        if 0<=k-i<=r-1-2*i) for k in range(r)]
        assert list(col[0]) == expected
        answers.append((j,len(flats),g))
    print("direct lattice control (r,s,h,n,residue)",(r,s,h,n,a),answers,flush=True)

direct_control()
cert,groups = {},{}
for r in range(5,17):
    m = (r-1)//2
    sets = {s:newton_endpoints(r,s) for s in range(2,r-1)}
    shared = findsep(set.union(*sets.values()),m)
    for s,ps in sets.items():
        cert[r,s] = shared if shared is not None else findsep(ps,m)
    print("unbounded Newton certificate",r,
          "common negative-axis magnitudes",None if shared is None else list(map(str,shared)),
          "certified s",[s for s in sets if cert[r,s] is not None],
          "distinct endpoint coefficient polynomials",len(set.union(*sets.values())),flush=True)

stats = {r:[0,0,0,None] for r in range(5,17)}
unresolved = []
local_sep = {}
for n in range(6,33):
    pre = residue_tabs(n,range(n))
    suf = residue_tabs(n,range(n-1,-1,-1))
    width,mask,mod = n+1,(1<<(n+1))-1,(1<<((n+1)*n))-1
    for r in range(5,min(n-1,16)+1):
        for s in range(2,r-1):
            for h in range(s+1,n-(r-s)+1):
                b = n-h
                packed = sum(pre[h][i]*suf[b][r-i] for i in range(s))%mod
                hist = [(packed>>(a*width))&mask for a in range(n)]
                assert sum(hist)==sum(comb(h,i)*comb(b,r-i) for i in range(s))
                J = max(hist)
                rec = (J,n,s,h,hist.index(J))
                v = stats[r]
                v[0] += 1
                v[1] += J+1
                if v[3] is None or rec>v[3]:
                    v[3] = rec
                if cert[r,s] is not None:
                    v[2] += 1
                    continue
                g,e = base(r,s,h,b),euler(r)
                ps,m = [g,lin([(1,g),(-J,e)])],(r-1)//2
                sep = local_sep.get((r,s))
                if sep is None or not separates(ps,sep,m):
                    sep = findsep(ps,m)
                if sep is None:
                    unresolved.append((r,s,h,n,hist.index(J),J,g))
                else:
                    local_sep[r,s] = sep
                    v[2] += 1

for r,(tuples,prefixes,certified,rec) in stats.items():
    J,n,s,h,a = rec
    g = base(r,s,h,n-h)
    print("grid r,tuples,integer prefixes,certified tuples,max(J,n,s,h,residue)",
          r,tuples,prefixes,certified,rec,flush=True)
    print("largest-class discriminant degree, critical intervals, (j,sqf degree,negative Sturm count)",
          audit(g,euler(r),J),flush=True)
print("unresolved tuples",len(unresolved))
for r,s,h,n,a,J,g in unresolved[:5]:
    print("unresolved audit",(r,s,h,n,a,J),g,audit(g,euler(r),J),flush=True)
```
