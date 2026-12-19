```python
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import accumulate
from math import comb, factorial, gcd, prod
from time import monotonic
import numpy as np
from sympy import Poly, Rational, symbols

# Rebuild B and certify its rays in the same process; no files from earlier runs.
start = monotonic()
X = symbols("M")
slopes = [(a,b) for b in range(2,7) for a in range(1,b) if gcd(a,b)==1]

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((v,)+s for v in range(1,min(n,cap)+1) for s in parts(n-v,v))

def vertical(top, bot):
    return len(bot)<=len(top) and all(
        w-(bot[i] if i<len(bot) else 0) in (0,1) for i,w in enumerate(top))

def dominates(x,y):
    return all(a>=b for a,b in zip(accumulate(x+(0,)*len(y)),
                                   accumulate(y+(0,)*len(x))))

@cache
def col(x,j):
    return sum(w>=j for w in x)

@cache
def cfac(x):
    return Counter((w-j,col(x,j)-i) for i,w in enumerate(x) for j in range(1,w+1))

@cache
def mac(top,bot):
    C = {w for i,w in enumerate(top) if i>=len(bot) or w!=bot[i]}
    f = Counter()
    for i,w in enumerate(bot):
        if w==top[i]:
            for j in C:
                if j<=w:
                    a,l,m = w-j,col(top,j)-i-1,col(bot,j)-i-1
                    f[a,l+1] += 1
                    f[a+1,l] -= 1
                    f[a,m+1] -= 1
                    f[a+1,m] += 1
    return f

@cache
def hl(top,bot):
    f = Counter()
    for j in set(top):
        m,s = top.count(j),col(top,j)-col(bot,j)
        assert 0<=s<=m
        for e in range(s):
            f[0,m-e] += 1
            f[0,e+1] -= 1
    return f

def factor(lam,other,pieri):
    f = cfac(lam).copy()
    f.subtract(cfac(other))
    f.update(pieri)
    return {k:v for k,v in f.items() if v}

one = np.array([[1]],dtype=object)

def mul(P,a,b):
    r,s = P.shape
    Q = np.zeros((r+a,s+b),dtype=object)
    Q[:r,:s] = P
    Q[a:,b:] -= P
    return Q

def combine(terms):
    den = Counter()
    for _,_,f in terms:
        for k,v in f.items():
            den[k] = max(den[k],-v)
    pieces = []
    for sign,P,f in terms:
        ex = den.copy()
        ex.update(f)
        for (a,b),v in ex.items():
            assert v>=0
            for _ in range(v):
                P = mul(P,a,b)
        pieces.append((sign,P))
    N = np.zeros(tuple(max(P.shape[i] for _,P in pieces) for i in (0,1)),dtype=object)
    for sign,P in pieces:
        r,s = P.shape
        N[:r,:s] += P if sign==1 else -P
    ii,jj = np.nonzero(N)
    if not len(ii):
        return None
    N = N[:max(ii)+1,:max(jj)+1]
    for (a,b),v in den.items():
        for _ in range(v):
            r,s = N.shape[0]-a,N.shape[1]-b
            assert min(r,s)>0 and a+b>0
            Q = N[:r,:s].copy()
            x,y = a,b
            while x<r and y<s:
                Q[x:,y:] += Q[:r-x,:s-y].copy()
                x,y = 2*x,2*y
            assert np.array_equal(mul(Q,a,b),N)
            N = Q
    return N

@cache
def hlps(mu):
    l = len(mu)
    return Fraction(3**(sum(i*w for i,w in enumerate(mu))-comb(l,2))
                    *prod(3**i-5 for i in range(l)),
                    prod(1-3**i for m in Counter(mu).values() for i in range(1,m+1)))

@cache
def raw(j,p):
    P = [1]
    for v in range(1,p+1):
        P = [a*(v-j)+b for a,b in zip(P+[0],[0]+P)]
    return tuple(P)

@cache
def powers(u,p):
    return tuple(u**e for e in range(p+1))

def at(P,x):
    y = 0
    for v in reversed(P):
        y = y*x+v
    return y

def inspect(P,L,R,st):
    # Return a negative integer witness if one exists, and the number of
    # integer zeros (None means the entire infinite interval is zero).
    P = list(P)
    while P and not P[-1]:
        P.pop()
    if not P:
        st["zero_poly"] += 1
        return None, None if R is None else R-L+1
    if R==L:
        st["singleton"] += 1
        v = at(P,L)
        return (L if v<0 else None),int(v==0)
    if min(P)>=0:
        st["descartes_origin"] += 1
        return None,0  # L is strictly positive.
    if max(P)<=0:
        return L,0
    F = P.copy()
    d = len(F)-1
    for i in range(1,d+1):
        for j in range(d-1,i-2,-1):
            F[j] += L*F[j+1]
    if min(F)>=0:
        st["descartes_left"] += 1
        return None,int(F[0]==0)
    if max(F)<=0:
        return (L if F[0]<0 else L+1),0
    if R is not None:
        G = [0]*(d+1)
        for i,(v,w) in enumerate(zip(F,powers(R-L,d))):
            for j in range(i,d+1):
                G[j] += v*w*comb(d-i,j-i)
        if min(G)>=0:
            st["descartes_bounded"] += 1
            return None,int(G[0]==0)+int(G[-1]==0)
    intervals = Poly.from_list(P[::-1],X,domain="ZZ").intervals(
        inf=L,sup=R,eps=Rational(1,4))
    st["isolations"] += 1
    st["isolated_roots"] += len(intervals)
    pts = {L,L+1}
    if R is not None:
        pts.update((R-1,R))
    for (left,right),mult in intervals:
        for endpoint in (left,right):
            f = int(endpoint//1)
            pts.update((f-1,f,f+1,f+2))
    zeros = 0
    for m in sorted(pts):
        if m>=L and (R is None or m<=R):
            v = at(P,m)
            if v<0:
                return m,zeros
            zeros += int(v==0)
    return None,zeros

def search(lam,mu,terms,st):
    p = sum(lam)-1
    fact = factorial(p)
    rows = defaultdict(list)
    for i,j,v in terms:
        rows[i].append((j,v))
    qs = sorted(rows)
    prep = {}
    zero = (0,)*(p+1)
    for i,row in rows.items():
        row.sort()
        pref = [zero]
        for j,v in row:
            pref.append(tuple(x+v*y for x,y in zip(pref[-1],raw(j,p))))
        prep[i] = tuple(j for j,v in row),pref

    @cache
    def events(i,u,L):
        js,pref = prep[i]
        scale = powers(u,p)
        j = 0
        out = []
        while j<len(js):
            t = max(L,(js[j]+u-1)//u)
            end = bisect_right(js,t*u,j+1)
            out.append((t,tuple((x-y)*s for x,y,s in zip(pref[end],pref[j],scale))))
            j = end
        return out

    def direct(k,d):
        return sum(v*comb(d-k*i-j+p,p) for i,j,v in terms if d>=k*i+j)

    sample = lam==(4,3,2,1) and mu==(3,2,2,2,1)
    st["pairs"] += 1
    for a,b in slopes:
        L0 = (5+b-1)//b
        for h in range(qs[-1]):
            ev = defaultdict(list)
            ev[L0]
            for i in qs:
                if i>h:
                    break
                for m,vec in events(i,b*(h-i)+a,L0):
                    ev[m].append(vec)
            stops = sorted(ev)
            P = zero
            st["rays"] += 1
            for z,L in enumerate(stops):
                R = stops[z+1]-1 if z+1<len(stops) else None
                if ev[L]:
                    P = tuple(map(sum,zip(P,*ev[L])))
                st["cells"] += 1
                hit,zeros = inspect(P,L,R,st)
                if hit is not None:
                    k,d = b*hit,(b*h+a)*hit
                    v = direct(k,d)
                    assert fact*v==at(P,hit) and v<0
                    raise ArithmeticError(("HIT",lam,mu,a,b,h,hit,k,d,v))
                if R is None:
                    st["max_tail_start"] = max(st["max_tail_start"],L)
                    st["zero_tails" if zeros is None else "positive_eventually"] += 1
                    if zeros is not None:
                        st["isolated_integer_tail_zeros"] += zeros
                else:
                    st["finite_positive"] += R-L+1-zeros
                    st["finite_zero"] += zeros
                if st["rays"]%997==1:
                    for m in {L,R if R is not None else L+11}:
                        assert fact*direct(b*m,(b*h+a)*m)==at(P,m)
                if sample and (a,b,h)==(5,6,5) and R is None:
                    vals = [direct(b*m,(b*h+a)*m) for m in range(L,L+p+1)]
                    assert all(fact*v==at(P,L+s) for s,v in enumerate(vals))
                    newton = []
                    while vals:
                        newton.append(vals[0])
                        vals = [y-x for x,y in zip(vals,vals[1:])]
                    print("sample",lam,mu,"a,b,h,L",a,b,h,L,"Newton",newton,
                          "M=101",direct(606,3535),flush=True)
    events.cache_clear()

B = {():{():one}}
total = Counter()
expected = {2:11,3:77,4:418,5:1320,6:4521,7:11275,8:30140,9:68167,10:157608}
for n in range(1,11):
    pn = parts(n,n)
    st = Counter()
    for lam in pn:
        nu = tuple(w-1 for w in lam if w>1)
        ts = defaultdict(list)
        for eta,P in B[nu].items():
            for mu in pn:
                if vertical(mu,eta):
                    ts[mu].append((1,P,factor(lam,nu,hl(mu,eta))))
        for rho in pn:
            if rho==lam:
                break
            if vertical(rho,nu):
                f = factor(lam,rho,mac(rho,nu))
                for mu,P in B[rho].items():
                    ts[mu].append((-1,P,f))
        B[lam] = {}
        value = Fraction(0)
        strict = []
        for mu,tlist in ts.items():
            P = combine(tlist)
            if P is None:
                continue
            B[lam][mu] = P
            terms = [(int(i),int(j),int(P[i,j])) for i,j in zip(*np.nonzero(P))]
            value += hlps(mu)*sum(v*(1<<i)*3**j for i,j,v in terms)
            if mu!=lam:
                assert not np.any(P[0])
                strict.append((mu,terms))
            else:
                diag = one
                for a,b in cfac(lam).elements():
                    diag = mul(diag,a,b)
                assert np.array_equal(diag,P)
        assert set(B[lam])=={mu for mu in pn if dominates(lam,mu)}
        assert value==prod(3**i-5*2**j for i,w in enumerate(lam) for j in range(w))
        for mu,terms in strict:
            search(lam,mu,terms,st)
    assert st["rays"]==expected.get(n,0)
    print("n",n,dict(sorted(st.items())),"elapsed",round(monotonic()-start,1),flush=True)
    tailmax = max(total["max_tail_start"],st["max_tail_start"])
    total.update(st)
    total["max_tail_start"] = tailmax
print("TOTAL",dict(sorted(total.items())),flush=True)
```
