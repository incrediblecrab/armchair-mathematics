```python
from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, isqrt
import numpy as np
import sympy as sp

# Split by total excess sum(a_i-1). For excess >=3, certify a lower
# bound at every length. For excess <=2, find the exact even-length minima.
W, S, INF = 4096, 1 << 28, 1 << 57

def bins(top):
    out = []
    lo = 1
    while lo <= top:
        hi = min(top, lo if lo <= 12 else 3*lo//2)
        out.append((lo, hi))
        lo = hi+1
    return out

A,M,D = bins(W),bins(W*W),bins(3*W)
na,nm,nd = len(A),len(M),len(D)
N = na*nm*nd
mh,dh = [y for _,y in M],[y for _,y in D]
E = np.array([[[isqrt((S*lo)**2//(d*e)) for d in dh] for e in dh]
              for lo,_ in M], dtype=np.int64)

def ix(a,j,d):
    return (a*nm+j)*nd+d

def large_excess(complete):
    js = {}
    inc = [set() for _ in A]
    for a,(al,ah) in enumerate(A):
        for b,(bl,bh) in enumerate(A):
            if al==ah and bl==bh:
                g = gcd(al,bl)
                choices = (g,) if complete else range(1,g+1)
                J = {bisect_left(mh,al*bl*q//g) for q in choices}
            else:
                lower = al*bl if complete else max(al,bl)
                J = {j for j,(ml,mu) in enumerate(M) if mu>=lower and ml<=ah*bh}
            js[a,b] = sorted(J)
            inc[a].update(J)

    V = np.full((4,na,nm,nd),INF,dtype=np.int64)
    end = np.full_like(V,INF)
    src,dst,ex,local = [],[],[],[]
    for a,(al,ah) in enumerate(A):
        f = min(3,al-1)
        K = [(0,0)]+[(lo,min(hi,ah-1)) for lo,hi in A if lo<ah
                       and not (al==ah and lo==hi and al*lo%2)]
        for j in inc[a]:
            s = min(W,M[j][1]//al)
            if complete or al==ah==1:
                for kl,kh in K:
                    d = bisect_left(dh,kh+s)
                    val = S*al*kl//(2*dh[d])-S//2
                    for p in range(3-f,4):
                        end[p,a,j,d] = min(end[p,a,j,d],val)
                    for b in range(na):
                        if j in js[a,b]:
                            V[f,b,j,d] = min(V[f,b,j,d],val)
            for t in inc[a]:
                incoming = min(W,M[t][1]//al)
                bydegree = {}
                for kl,kh in K:
                    d = bisect_left(dh,kh+s+incoming)
                    v = S*al*kl//(2*dh[d])-S//2
                    bydegree[d] = min(v,bydegree.get(d,INF))
                for d,v in bydegree.items():
                    src.append(ix(a,t,d))
                    dst.append(ix(a,j,d))
                    ex.append(f)
                    local.append(v)
    X,Y,F,C = [np.array(x,dtype=np.int64) for x in (src,dst,ex,local)]
    targets = [np.minimum(3,p+F)*N+Y for p in range(4)]
    for it in range(1,81):
        P = (V[...,None]+E[None,None,:,:,:]).min(axis=-2)
        T = np.full_like(V,INF)
        for p in range(4):
            v = P[p].ravel()[X]
            np.minimum.at(T.ravel(),targets[p],np.where(v<INF,v+C,INF))
        new = V.copy()
        for (a,b),jj in js.items():
            new[:,b,jj,:] = np.minimum(new[:,b,jj,:],T[:,a,jj,:])
        if np.array_equal(new,V):
            ok = (P<INF)&(end<INF)
            z = int((P[ok]+end[ok]).min())
            print("excess >=3, widths <=4096,",
                  "complete" if complete else "singleton ends, all interfaces",
                  "fixed point round",it,"lower bound",z,"/",S,"~",z/S,flush=True)
            return
        V = new
    raise RuntimeError("no fixed point")

for comp in (True,False):
    large_excess(comp)

# Reuse the open-run certificate from turn 4. Every graph with a bag
# wider than W has gap > 3 per such bag (use sqrt(3)<2).
op = Fraction(-864657572,268435456)
print("wide-bag case: certified gap per high bag >=",
      Fraction(8*isqrt(W),25*2)-Fraction(1,2)+2*op,flush=True)

# Removing two singletons from a run of length >=5 preserves R-L/2:
# the boundary degrees and contributions stay fixed and precisely two
# edges of degree product 4 disappear. Do not require a singleton middle
# when minimizing, since compression can move the middle.
B = 1 << 90
vals = defaultdict(dict)
counts = Counter()
for mods in ((2,),(3,),(2,2)):
    for runs in product(range(5),repeat=len(mods)+1):
        a = (1,)*runs[0]
        for w,t in zip(mods,runs[1:]):
            a += (w,)+(1,)*t
        L = len(a)
        if L<4 or L%2 or max(a[1:-1])==1:
            continue
        gg = tuple(gcd(x,y) for x,y in zip(a,a[1:]))
        for k in product(*(range(0,w,1 if w%2==0 else 2) for w in a)):
            for q in product(*(range(1,g+1) for g in gg)):
                thin = q!=gg
                if thin and (a[0]!=1 or a[-1]!=1):
                    continue
                m = tuple(x*y*z//g for x,y,z,g in zip(a,a[1:],q,gg))
                d = tuple(v+(x+y)//w for v,w,x,y in zip(k,a,(0,)+m,m+(0,)))
                hist = Counter()
                for w,v,e in zip(a,k,d):
                    if v:
                        hist[e*e] += w*v//2
                for n,e,f in zip(m,d,d[1:]):
                    hist[e*f] += n
                co = defaultdict(Fraction)
                co[1] = -Fraction(L,2)
                for p,n in hist.items():
                    t = max(t for t in range(1,isqrt(p)+1) if p%(t*t)==0)
                    sf = p//(t*t)
                    co[sf] += Fraction(n,t*sf)
                sig = tuple(sorted((j,c) for j,c in co.items() if c))
                lower = sum(isqrt((B*n)**2//p) for p,n in hist.items())-B*(L//2)
                eligible = not thin or 1 in a[L//2-1:L//2+1]
                rank = (not eligible,L,a,k,q)
                counts[thin] += 1
                old = vals[thin].get(sig)
                if old is None or rank<old[2]:
                    vals[thin][sig] = lower,lower+len(hist),rank,dict(sorted(hist.items()))
for thin,tab in sorted(vals.items()):
    sig = min(tab,key=lambda x:tab[x][0])
    lo,hi,rank,hist = tab[sig]
    assert all(v[0]>hi for s,v in tab.items() if s!=sig)
    assert not rank[0]
    expr = sum(sp.Rational(c.numerator,c.denominator)*sp.sqrt(p) for p,c in sig)
    print("excess <=2,", "strictly sparse" if thin else "complete",
          "compressed vectors",counts[thin],"exact minimum",expr,"~",float(expr))
    print("attained by (widths,k,q)",rank[2:],"degree products",hist,flush=True)
```
