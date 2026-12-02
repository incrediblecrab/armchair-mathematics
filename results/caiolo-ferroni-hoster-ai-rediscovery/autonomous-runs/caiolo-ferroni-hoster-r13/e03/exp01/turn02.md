```python
from math import comb, gcd
from functools import cache
from fractions import Fraction
import numpy as np

# Try to certify the packing simplex for every n, not just sampled n.
# Write |H|=a+1+s, |E\H|=r-a+t. The scaled vertex
# V = T*U + binom(n,r-1)*delta, where T counts tight (r-1)-sets,
# is a polynomial of total degree <= 2(r-1) in s,t.
# Test all its bivariate Newton coefficients for common separators.

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def test(r):
    R=r-1
    d=R//2
    zero=(0,)*(d+1)
    one=(1,)+(0,)*d
    def lin(terms):
        v=list(zero)
        for k,p in terms:
            for i,b in enumerate(p):
                v[i]+=k*b
        return tuple(v)
    def step(p,m,sign):
        # sign*(1+x+...+x^(m-1))*p, retaining coefficients 0 through d
        v=[]; w=0
        for i,b in enumerate(p):
            w+=b
            if i>=m: w-=p[i-m]
            v.append(sign*w)
        return tuple(v)
    def D(k,p): return step(p,k+1,(-1)**(k+1))
    def L(k,p): return step(p,k,(-1)**(k+1))
    def gam(p):
        g=[]
        for i,b in enumerate(p):
            g.append(b-sum(v*C(R-2*j,i-j) for j,v in enumerate(g)))
        return tuple(g)
    fb=[one]
    for k in range(1,r):
        fb.append(lin((C(k,i),D(k-i,fb[i])) for i in range(k)))
    uterm=[gam(L(r-i,fb[i])) for i in range(r)]
    @cache
    def U(n):
        return lin((C(n,i),p) for i,p in enumerate(uterm))
    @cache
    def sat(a,j,i):
        return lin([(C(j,k),D(a+j-i-k,fb[i+k])) for k in range(j+1)]
                   +[(C(j,k),D(j-k,sat(a,k,i))) for k in range(j)])
    @cache
    def jrow(a,h,j):
        return lin((C(h,i),gam(L(r-a-j,sat(a,j,i)))) if i<a
                   else (-C(h,i),uterm[i+j]) for i in range(r-j))
    def delta(a,h,o):
        return lin((C(o,j),jrow(a,h,j)) for j in range(r-a))
    def vertex(a,s,t):
        h=a+1+s; o=r-a+t; n=h+o
        T=sum(C(h,i)*C(o,R-i) for i in range(a,r))
        return lin(((T,U(n)),(C(n,R),delta(a,h,o))))
    if r==9:
        assert lin(((1,U(121)),(11,delta(5,11,110)),(121,delta(8,10,111)))) == (
            839649662721,214674421851894,3327757145952617,
            7091189838361135,1244529596287198)

    def newton(values):
        out=[]
        while values:
            out.append(values[0])
            values=[tuple(y-x for x,y in zip(p,q))
                    for p,q in zip(values,values[1:])]
        return out
    weights={}; strict=set(); count=0; zeros=0
    def record(w,idx,required=False):
        nonlocal count,zeros
        if not any(w):
            assert not required
            zeros+=1
            return
        count+=1
        g=gcd(*w)
        p=tuple(v//g for v in w)
        weights.setdefault(p,idx)
        if required: strict.add(p)

    for i,w in enumerate(newton([U(r+1+i) for i in range(R+1)])):
        record(w,("U",i),i==0)
    N=2*R
    for a in range(1,r):
        rows=[newton([vertex(a,s,t) for t in range(N-s+1)])
              for s in range(N+1)]
        check=[]
        for j in range(N+1):
            ws=newton([row[j] for row in rows[:N-j+1]])
            for i,w in enumerate(ws):
                record(w,(a,i,j),i==j==0)
                check.append((C(N+3,i)*C(N+5,j),w))
        assert lin(check)==vertex(a,N+3,N+5)

    for w,idx in weights.items():
        if min(w[0],w[-1])<0 or (w in strict and min(w[0],w[-1])==0):
            print("endpoint obstruction",r,idx,w,"weights",count,flush=True)
            return

    # Floating roots only choose where to look. Acceptance uses integer
    # evaluations of every Newton weight, strict at every constant index.
    roots=sorted(-v.real for v in np.roots(np.array(U(r+1)[::-1],dtype=float)))
    grid=sorted({Fraction(k,256)*Fraction(2)**e
                 for e in range(-32,13) for k in range(256,512)},
                key=lambda x:(x.denominator,x.numerator))
    points=[]; margins=[]
    ws=list(strict)+[w for w in weights if w not in strict]
    for j in range(1,d):
        sign=(-1)**j
        blockers=[]
        for x in grid:
            if not roots[j-1]<float(x)<roots[j]: continue
            p,q=-x.numerator,x.denominator
            powers=[sign*p**k*q**(d-k) for k in range(d+1)]
            def val(w): return sum(y*b for y,b in zip(w,powers))
            if any(val(w)<int(w in strict) for w in blockers): continue
            bad=next((w for w in ws if val(w)<int(w in strict)),None)
            if bad is not None:
                blockers.append(bad)
                continue
            points.append(str(-x))
            margins.append((min(map(val,ws)),min(map(val,strict))))
            break
        else:
            print("no common grid separator",r,"gap",j,"earlier",points,
                  "blocker indices",[weights[w] for w in blockers[-5:]],
                  "nonzero weights",count,flush=True)
            return
    print("ALL n >= r+1",r,"nonzero/zero/unique",count,zeros,len(weights),
          "separators",points,
          "minimum signed primitive weight / strict weight",margins,flush=True)

for r in range(7,19):
    test(r)
```
