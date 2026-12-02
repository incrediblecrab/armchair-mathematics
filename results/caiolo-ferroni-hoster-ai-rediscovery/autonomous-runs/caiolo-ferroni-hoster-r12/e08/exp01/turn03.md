```python
from math import comb, inf
from functools import cache
from fractions import Fraction
import numpy as np

def C(n,j):
    return comb(n,j) if 0 <= j <= n else 0

def spread(f,p,d,w):
    for i,c in enumerate(p):
        a = c*w
        for j in range(i,i+d+1):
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
def sat(k,b,i):
    # Coefficient of binom(s,i) in the bottom row of A^{-1}
    # at the top of L(U_{k,s}) x B_b, for 0 <= i < k.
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

@cache
def basic(r,j):
    return T(r,j,B(j))

@cache
def U(r,n):
    return tuple(sum(C(n,j)*basic(r,j)[i] for j in range(r))
                 for i in range((r-1)//2+1))

@cache
def correctionrows(r,k,s):
    rows = []
    for b in range(r-k):
        p = [0]*((r-1)//2+1)
        for i in range(min(s,r-1-b)+1):
            if i<k:
                g = T(r,k+b,sat(k,b,i))
                w = C(s,i)
            else:
                g = basic(r,i+b)
                w = -C(s,i)
            for t,a in enumerate(g):
                p[t] += w*a
        rows.append(tuple(p))
    return rows

@cache
def control(r,k,s,o):
    m = r-1
    v = sum(C(s,j)*C(o,m-j) for j in range(k,m+1))
    total = C(s+o,m)
    w = [v*a for a in U(r,s+o)]
    for b,row in enumerate(correctionrows(r,k,s)):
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

def newton(r,k,u0=0,v0=0,axis=None):
    D = 2*(r-1)
    def val(u,v):
        return control(r,k,k+1+u0+u,r-k+1+v0+v)
    if axis is not None:
        du,dv = axis
        return {(du*i,dv*i):p for i,p in enumerate(diffs([val(du*j,dv*j)
                for j in range(D+1)])) if any(p)}
    f = [diffs([val(u,v) for v in range(D-u+1)]) for u in range(D+1)]
    out = {}
    for j in range(D+1):
        for i,p in enumerate(diffs([row[j] for row in f[:D-j+1]])):
            if any(p):
                out[i,j] = p
    for u,v in [(D+7,2*D+1),(0,D+3)]:
        check = [0]*((r-1)//2+1)
        for (i,j),p in out.items():
            w = C(u,i)*C(v,j)
            for t,a in enumerate(p):
                check[t] += w*a
        assert tuple(check) == val(u,v)
    return out

def signs(p,sep):
    d = len(p)-1
    return [p[0]] + [(-1)**i * sum(c*z.numerator**j*z.denominator**(d-j)
                    for j,c in enumerate(p)) for i,z in enumerate(sep,1)] + [p[-1]]

def diagnose(polys):
    roots = []
    for key,p in polys.items():
        d = len(p)-1
        if min(p)<0:
            return ("negative coefficient",key,p)
        i = next(i for i,c in enumerate(p) if c)
        j = max(t for t,c in enumerate(p) if c)
        a = max(p)
        z = np.roots([c/a for c in p[i:j+1][::-1]])
        if any(abs(q.imag)>1e-8*(1+abs(q.real)) or q.real>=0 for q in z):
            return ("nonreal proposal",key,p)
        roots.append((key,[0.]*i+sorted(-z.real)+[inf]*(d-j)))
    sep = []
    for i in range(d-1):
        lo,k = max((z[i],k) for k,z in roots)
        hi,l = min((z[i+1],k) for k,z in roots)
        if lo >= hi:
            return ("no common open gap proposal",i+1,lo,k,hi,l)
        for den in [2**j for j in range(50)]:
            a = int(lo*den)+1
            if a<hi*den:
                sep.append(Fraction(-a,den))
                break
        else:
            return ("no dyadic proposal",)
    values = {k:signs(p,sep) for k,p in polys.items()}
    minima = list(map(min,zip(*values.values())))
    if min(minima)<0 or min(minima[1:-1])<=0:
        return ("exact sign check failed",minima)
    return ("weak endpoints certified",list(map(str,sep)),minima,
            "strict endpoints at every Newton origin",
            all(min(v)>0 for k,v in values.items() if k[1:]==(0,0)))

assert U(3,4)==(3,5)
for r in (9,11,13):
    allp = {(0,i,0):p for i,p in enumerate(diffs([U(r,r+2+i) for i in range(r)])) if any(p)}
    for k in range(1,r):
        allp.update({(k,i,j):p for (i,j),p in newton(r,k).items()})
    ans = diagnose(allp)
    print("r",r,"unbounded controls",len(allp),ans,flush=True)
    if ans[0]!="weak endpoints certified":
        uni = {t:p for t,p in allp.items() if t[0]==0}
        for k in range(1,r):
            part = {t:p for t,p in allp.items() if t[0]==k}
            print("  capacity",k,diagnose(uni|part)[:4])
        # See if the obstruction persists for actual rational controls at
        # extreme but finite n; these are not mistaken for actual matroids.
        raw = {}
        for n in (r+2,2*r,8*r,64*r,10000*r):
            group = {(0,n,0):U(r,n)}
            for k in range(1,r):
                for a in {0,1,2,4,8,(n-r-2)//4,(n-r-2)//2,
                          3*(n-r-2)//4,n-r-3,n-r-2}:
                    if 0<=a<=n-r-2:
                        s = k+1+a
                        group[k,n,s] = control(r,k,s,n-s)
            raw.update(group)
            print("  n",n,"actual control separation",diagnose(group)[:3])
        print("  pooled across n:",diagnose(raw)[:6],flush=True)
```
