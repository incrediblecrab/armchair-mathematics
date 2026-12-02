```python
from functools import cache
from fractions import Fraction as F
from math import comb, prod
import numpy as np

@cache
def gb(q,n,k):
    if k < 0 or k > n: return 0
    if k == 0 or k == n: return 1
    return gb(q,n-1,k-1) + q**k*gb(q,n-1,k)

def cols(q,r):
    n = r-1
    C = [[0]*16 for _ in range(n//2+1)]
    for J in range(1<<n):
        ranks = [j for j in range(1,r) if J>>(j-1)&1] + [r]
        su = [1]*len(ranks)
        for i in reversed(range(len(ranks)-1)):
            j,k = ranks[i:i+2]
            su[i] = gb(q,r-j,k-j)*su[i+1]
        a = ranks[0]
        terms = [(0,(gb(q,r,a)-gb(q,3,a))*su[0])]
        m = 0
        for i,j in enumerate(ranks[:-1]):
            if j>4: break
            m |= 1<<(j-1)
            k = ranks[i+1]
            terms.append((m,(gb(q,r-j,k-j)-gb(q,4-j,k-j))*su[i+1]))
        for S in range(1<<(n-1)):
            if (S & (S<<1)) or (S & J): continue
            d = S.bit_count()
            e = (-1)**(n-d-J.bit_count())
            for m,v in terms: C[d][m] += e*v
    return C

def make(n,l,i,planes,spans):
    # planes: (multiplicity, points, spanned lines, point-line flags).
    sums = [sum(w*a for w,*v in planes for a in [([1]+v)[j]]) for j in range(4)]
    p = [1,n,l,i]+sums
    return tuple(p+(p if spans else [0]*8))

def parallel(q,m):                 # z in K, |K|=m
    n = m*q*q
    l = m*q*(q+1)
    i = l*q
    if m>=2:
        l += q**4
        i += q**4*m
    planes = [(m,q*q,q*(q+1),q*q*(q+1))]
    if m>=2:
        planes.append((q*q*(q+1),m*q,m+q*q,m*q*(1+q)))
    return make(n,l,i,planes,m>=2)

def skew(q,m):                     # x in K, z=xy
    n = m*q
    sec = comb(n,2)-m*comb(q,2)-q*comb(m,2)
    l = m+(q if m>=2 else 0)+sec
    i = m*q+(q*m if m>=2 else 0)+2*sec
    planes = []
    def arc(count,h):
        if h>=3: planes.append((count,h,comb(h,2),h*(h-1)))
    arc(q*(q-1)*(1+q-m),m)
    arc(q*(q-1)*m,m-1)
    if m>=2:
        h = q+m-1
        sec = (q-1)*(m-1)
        planes.append((m*q,h,2+sec,q+m+2*sec))
    return make(n,l,i,planes,m>=2)

def evaluate(g,z):
    a,b = z.numerator,z.denominator
    return sum(c*(-a)**i*b**(len(g)-1-i) for i,c in enumerate(g))

def separators(G,q):
    # Floating roots only propose locations; every sign bound uses integers.
    if min(min(g[0],g[-1]) for g in G)<=0: return "endpoint fails"
    intervals = []
    for g in G:
        rr = np.roots([float(v/g[0]) for v in reversed(g)])
        if any(abs(x.imag)>1.e-6*(1+abs(x.real)) or x.real>=0 for x in rr):
            a,b,c,*d = g
            disc = b*b-4*a*c if not d else (b*b*c*c-4*a*c**3-4*d[0]*b**3-27*a*a*d[0]**2+18*a*b*c*d[0])
            return ("individual failed proposal",disc)
        intervals.append(sorted(-x.real for x in rr))
    bounds = [(max(a[i] for a in intervals),min(a[i+1] for a in intervals))
              for i in range(len(intervals[0])-1)]
    if not all(lo<hi for lo,hi in bounds): return "no common gap proposed"
    cert = []
    for i,(lo,hi) in enumerate(bounds):
        z = F((lo+hi)/2).limit_denominator(10000)
        vals = [evaluate(g,z) for g in G]
        margin = -max(vals) if i==0 else min(vals)
        assert margin>0
        cert.append((str(z),margin))
    return cert

def maxratio(G):
    # A two-type mixture normalized by its middle coefficient traces a segment
    # (A/B,C/B). Max of 4uv over the convex hull lies on its boundary.
    points = {}
    for g,name in G.items():
        a,b,c = g
        points[F(a,b),F(c,b)] = name
    P = sorted(points)
    def cross(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1])
    def half(seq):
        h = []
        for p in seq:
            while len(h)>=2 and cross(h[-2],h[-1],p)<=0: h.pop()
            h.append(p)
        return h[:-1]
    hull = half(P)+half(reversed(P))
    best = (F(-1),None)
    for k,(u,v) in enumerate(hull):
        x,y = hull[k-1]
        du,dv = x-u,y-v
        ts = [F(0)]
        if du*dv<0:
            s = -(u*dv+v*du)/(2*du*dv)
            if 0<s<1: ts.append(s)
        for s in ts:
            R = 4*(u+s*du)*(v+s*dv)
            if R>best[0]: best = R,(points[u,v],points[x,y],s)
    return best

for q in (2,3,4,5,7,11,17,31,61,127,257,1009):
    full = parallel(q,q)
    pref = {parallel(q,m):("parallel planes",m) for m in range(q+1)}
    pref.update({skew(q,m):("skew rulings",m) for m in range(q+1)})
    pref[make(1,0,0,[],False)] = ("point",1)
    virtual = [tuple(x if m & ~T == 0 else 0 for m,x in enumerate(full))
               for T in range(16)]
    for r in (6,7):
        C = cols(q,r)
        N = (q-1)**(r-4)
        def gamma(p):
            return tuple(c[0]+N*sum(c[i]*(p[i]-full[i]) for i in range(1,16)) for c in C)
        G = {gamma(p):t for p,t in pref.items()}
        cert = separators(G,q)
        relaxed = separators([gamma(p) for p in virtual],q)
        print("q,r",q,r,"realized",len(G),"separator",cert,
              "16-status relaxation",relaxed,flush=True)
        if r==6:
            R,(s,t,h) = maxratio(G)
            print("  exact continuous-mixture max R",R,
                  "patterns",s,t,"normalized weight",h,flush=True)
        if q==3:
            assert gamma(full) == ((13590720,35567637,12919776) if r==6
                                   else (10274584320,34584794793,21926653614,1420971840))
```
