```python
from math import comb
from functools import cache
from fractions import Fraction
import numpy as np

def C(n,j):
    return comb(n,j) if 0 <= j <= n else 0

def spread(f,p,gap,w):
    for i,c in enumerate(p):
        a = w*c
        for j in range(i,i+gap+1):
            f[j] += a

@cache
def B(j):
    if not j:
        return (1,)
    f = [0]*(j+1)
    for i in range(j):
        spread(f,B(i),j-i,(-1)**(j-i+1)*C(j,i))
    return tuple(f)

@cache
def S(k,s,b):
    f = [0]*(k+b+1)
    for j in range(b+1):
        for i in range(k):
            d = k+b-i-j
            spread(f,B(i+j),d,(-1)**(d+1)*C(b,j)*C(s,i))
        if j<b:
            spread(f,S(k,s,j),b-j,(-1)**(b-j+1)*C(b,j))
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

@cache
def U(r,n):
    return tuple(sum(C(n,j)*T(r,j,B(j))[i] for j in range(r))
                 for i in range((r-1)//2+1))

@cache
def rows(r,k,s):
    out = []
    for b in range(r-k):
        h = list(T(r,k+b,S(k,s,b)))
        for j in range(k,min(r-b-1,s)+1):
            w = C(s,j)
            for i,c in enumerate(T(r,j+b,B(j+b))):
                h[i] -= w*c
        out.append(tuple(h))
    return out

def control(r,k,s,o):
    m = r-1
    v = sum(C(s,j)*C(o,m-j) for j in range(k,m+1))
    total = C(s+o,m)
    w = [v*a for a in U(r,s+o)]
    for b,row in enumerate(rows(r,k,s)):
        c = total*C(o,b)
        for i,a in enumerate(row):
            w[i] += c*a
    return tuple(w)

def diffs(col):
    first = []
    while col:
        first.append(col[0])
        col = [tuple(y-x for x,y in zip(p,q)) for p,q in zip(col,col[1:])]
    return first

def newton(r,k):
    # s=k+1+u, outside=r-k+1+v. The control numerator has total
    # degree <=2(r-1): each of its two factors has degree <= r-1.
    D = 2*(r-1)
    f = [diffs([control(r,k,k+1+u,r-k+1+v) for v in range(D-u+1)])
         for u in range(D+1)]
    out = {}
    for j in range(D+1):
        for i,p in enumerate(diffs([row[j] for row in f[:D-j+1]])):
            if any(p):
                out[i,j] = p
    for u,v in [(D+7,2*D+1),(5,0),(0,7)]:
        check = [0]*((r-1)//2+1)
        for (i,j),p in out.items():
            w = C(u,i)*C(v,j)
            for t,a in enumerate(p):
                check[t] += w*a
        assert tuple(check) == control(r,k,k+1+u,r-k+1+v)
    return out

def signs(p,sep):
    d = len(p)-1
    return [p[0]] + [(-1)**i * sum(c*z.numerator**j*z.denominator**(d-j)
                    for j,c in enumerate(p)) for i,z in enumerate(sep,1)] + [p[-1]]

def diagnose(polys):
    badend = [(k,p) for k,p in polys.items() if p[0]<=0 or p[-1]<=0]
    if badend:
        return ("endpoint",len(badend),badend[0])
    roots = []
    for k,p in polys.items():
        a = max(map(abs,p))
        z = np.roots([c/a for c in p[::-1]])
        if np.max(abs(z.imag)) > 1e-8 or np.max(z.real)>=0:
            return ("no real-root proposal",k,p)
        roots.append((k,sorted(-z.real)))
    sep = []
    for i in range(len(roots[0][1])-1):
        lo,k = max((z[i],k) for k,z in roots)
        hi,l = min((z[i+1],k) for k,z in roots)
        if lo >= hi:
            return ("no common gap proposal",i+1,lo,k,hi,l)
        for den in [2**j for j in range(50)]:
            a = int(lo*den)+1
            if a<hi*den:
                sep.append(Fraction(-a,den))
                break
        else:
            return ("no dyadic proposal",)
    margins = list(map(min,zip(*(signs(p,sep) for p in polys.values()))))
    assert min(margins)>0
    return ("certified",list(map(str,sep)),margins)

assert U(3,4)==(3,5) and S(4,4,3)==B(7)
for r in (9,11,13):
    allp = {}
    uni = diffs([U(r,r+2+i) for i in range(r)])
    allp.update({(0,i,0):p for i,p in enumerate(uni) if any(p)})
    for k in range(1,r):
        part = newton(r,k)
        allp.update({(k,i,j):p for (i,j),p in part.items()})
    ans = diagnose(allp)
    print("r",r,"nonzero Newton controls incl uniform",len(allp),
          "unbounded common certificate:",ans,flush=True)
    if ans[0] != "certified":
        print("per capacity:",[(k,diagnose({t:p for t,p in allp.items()
              if t[0] in (0,k)})[:3]) for k in range(1,r)],flush=True)
```
