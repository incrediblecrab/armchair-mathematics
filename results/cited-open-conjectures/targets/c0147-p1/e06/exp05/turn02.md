```python
from collections import Counter
from functools import cache
from math import comb, factorial
from time import monotonic

def conjugate(p):
    return tuple(sum(a >= j for a in p) for j in range(1, p[0]+1))

def complement(p, width, height):
    return tuple(width-a for a in reversed(p+(0,)*(height-len(p))) if a < width)

def leg_zero_arms(p):
    return Counter(a for i, row in enumerate(p)
                   for a in range(row-(p[i+1] if i+1<len(p) else 0)))

def layers(r):
    mu = (7,)*r + (3,)*r + (2,)*r
    lam = (3,)*(4*r)
    alpha, beta = conjugate(lam), conjugate(mu)
    # Exact Kronecker encoding. At every root we decode, K(1) is
    # bounded by the number of row-weak fillings without column restrictions.
    bits = (comb(4*r+6, 6)**3).bit_length()+1
    mask = (1 << bits)-1

    def strips(base, d):
        if not base:
            yield (d,) if d else ()
        elif len(base)==1:
            a = base[0]
            for j in range(min(d,a)+1):
                yield (a+d-j,j) if j else (a+d,)
        else:
            a,b = base
            for j in range(min(a-b,d)+1):
                for l in range(min(b,d-j)+1):
                    yield (a+d-j-l,b+j,l) if l else (a+d-j,b+j)

    @cache
    def K(shape, wt):
        if shape == wt:
            return 1
        if (len(shape)>len(wt) or shape[0]<wt[0] or
            (len(shape)>2 and sum(shape[:2])<sum(wt[:2]))):
            return 0
        if len(shape)==1:
            return 1 << (bits*sum(i*x for i,x in enumerate(wt)))
        if len(wt)==2:
            return 1 << (bits*(wt[1]-shape[1]))
        ans = 0
        for i,row in enumerate(shape):
            d = row-i-wt[0]
            if d<0:
                break
            base = tuple(x+1 for x in shape[:i])+shape[i+1:]
            total = sum(K(v,wt[1:]) for v in strips(base,d))
            ans += (-1)**i * (total << (bits*d))
        return ans

    def decode(w):
        a = K(alpha,w)
        assert a>=0
        out = []
        while a:
            out.append(a & mask)
            a >>= bits
        if out:
            assert len(out)-1 == sum(i*x for i,x in enumerate(w))-sum(i*x for i,x in enumerate(alpha))
            assert out[-1]==1 and sum(out)<=mask
        return out

    f = decode(beta)
    g = Counter()
    for col,m in Counter(beta).items():
        delta = list(beta)
        delta.remove(col)
        if col>1:
            delta.append(col-1)
        for j in range(m):
            for i,c in enumerate(f):
                g[i+j] -= c
        for old,copies in Counter(delta).items():
            if old<col:
                continue
            eta = delta.copy()
            eta.remove(old)
            eta.append(old+1)
            u = decode(tuple(sorted(eta,reverse=True)))
            for j in range(m):
                for i,c in enumerate(u):
                    g[i+j] -= c
                    g[i+j+copies] += c
    K.cache_clear()
    g = [g[i] for i in range(1+max(i for i in g if g[i]))]

    # The only rectangle specified by the named shapes without adding
    # extra rows or columns is (7^(4r)). Transport *P*, not *J*, by (84).
    muc, lac = complement(mu,7,4*r), complement(lam,7,4*r)
    assert muc==(7,)*r+(5,)*r+(4,)*r and lac==(4,)*(4*r)
    # The two integral factors agree mod t^2 exactly when these agree.
    assert leg_zero_arms(mu)==leg_zero_arms(muc)
    return f,g,sum(muc)

def certify(f,g,n,kmin):
    H = max(len(f)-1,len(g)-1,kmin)
    @cache
    def binom(j):
        return comb(j+n-1,n-1) if j>=0 else 0
    def L(a,j):
        return sum(c*binom(j-i) for i,c in enumerate(a) if c and i<=j)
    def M(h):
        k=max(kmin,h+1)
        return L(f,k+h)+L(g,h)
    finite = [M(h) for h in range(H+1)]
    # Ordinary coefficients of (n-1)! M(H+x). One sign means no
    # positive real root, not merely no negative sampled values.
    tail = [0]*n
    for a,s,b in ((f,2,1),(g,1,0)):
        for j,c in enumerate(a):
            if c==0:
                continue
            poly=[c]
            for i in range(1,n):
                v=s*H+b-j+i
                poly=[v*poly[0]]+[v*y+s*x for x,y in zip(poly,poly[1:])]+[s*poly[-1]]
            for i,x in enumerate(poly):
                tail[i]+=x
    for x in (0,1,3):
        assert sum(c*x**i for i,c in enumerate(tail))==factorial(n-1)*M(H+x)
    assert tail[-1]==(2**(n-1))*sum(f)+sum(g)
    roots=[]
    if any(v<0 for v in tail):
        from sympy import Poly, Symbol, Rational, ceiling
        roots=Poly.from_list(tail[::-1],Symbol("x")).intervals(inf=0,eps=Rational(1,4))
        end=H+2+max((int(ceiling(b)) for (a,b),m in roots),default=0)
        finite.extend(M(h) for h in range(H+1,end+1))
    first=next(((i,max(kmin,i+1),v) for i,v in enumerate(finite) if v),None)
    neg=next(((i,max(kmin,i+1),v) for i,v in enumerate(finite) if v<0),None)
    print("n,kmin,H",n,kmin,H,"first(h,k,M)",first,"negative",neg,
          "tail degree, positive/zero/negative power coefficients",
          n-1,(sum(v>0 for v in tail),tail.count(0),sum(v<0 for v in tail)),
          "leading",tail[-1],"positive-ray roots",roots)

start=monotonic()
for r in range(3,9):
    f,g,n=layers(r)
    print("minimal-rectangle complement r",r,
          "F0(deg, valuation, sum)",(len(f)-1,next(i for i,v in enumerate(f) if v),sum(f)),
          "F1(deg, valuation, sum)",(len(g)-1,next(i for i,v in enumerate(g) if v),sum(g)))
    certify(f,g,n,4)
    print("elapsed",round(monotonic()-start,1),flush=True)
```
