```python
from functools import cache
from fractions import Fraction as F
from math import gcd
from functools import reduce
from sympy import Poly, Rational, symbols

z = symbols("z")

@cache
def gb(n,k,q):
    if k==0 or k==n: return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): v[i+j]+=x*y
    return v

@cache
def G(n,q):
    if n<=1: return (1,)
    d=n-1
    v=[0]*(1+d//2)
    for j,x in enumerate(G(d,q)): v[j]=q**d*x
    for i in range(1,d):
        h=gb(d,i,q)*q**(d-i)
        for j,x in enumerate(mul(G(i,q),G(d-i,q))): v[j+1]+=h*x
    return tuple(v)

def rows(d,q):
    k=d//2
    a=[G(d,q)]
    for i in range(1,d):
        h=gb(d,i,q)
        a.append((0,)+tuple(h*x for x in mul(G(i,q),G(d-i,q))))
    return [v+(0,)*(k+1-len(v)) for v in a]

def values(a,t):
    k=len(a[0])-1
    powers=[(-t.numerator)**j*t.denominator**(k-j) for j in range(k+1)]
    return [sum(x*y for x,y in zip(v,powers)) for v in a]

def original_min(v,q):
    u=v[-1]
    h=1
    for w in reversed(v[:-1]):
        h*=q
        u=h*w+min(u,q*u)
    return u

# Try cuts just beyond the roots of G_d(-q*t). At such a cut check
# (1) the original relaxation;
# (2) all 1 >= p1 >= ... >= p[d-1] >= 0 (prefix vertices);
# (3) the entire nonnegative cone of row polynomials (no monotonicity).
def test(d,q):
    a=rows(d,q)
    k=d//2
    c=[(-q)**j*v for j,v in enumerate(G(d,q))]
    g=reduce(gcd,c)
    P=Poly.from_list([v//g for v in reversed(c)],z)
    eps=Rational(1,2**28)
    intervals=P.intervals(eps=eps)
    assert len(intervals)==P.degree() and all(m==1 and l>0 for (l,r),m in intervals)
    assert a[0][0]>0 and a[1][-1]>0 and all(row[-1]>=0 for row in a)
    bad=[[],[],[]]
    sample=[]
    for j,((l,r),_) in enumerate(intervals[:k-1],1):
        right=intervals[j][0][0] if j<len(intervals) else r+1
        # A rational strictly beyond this root, still before the next.
        t=F(r+min(eps,(right-r)/2))*q
        sign=(-1)**j
        v=[sign*u for u in values(a,t)]
        assert v[0]>0
        b=v[0]
        m=b
        for u in v[1:]:
            b+=u
            m=min(m,b)
        if original_min(v,q)<=0: bad[0].append(j)
        if m<=0: bad[1].append(j)
        if min(v)<0: bad[2].append(j)
        sample.append(t)
    return bad,sample

for q in (2,3,4,5,8,16,64,256,2**14):
    failures=[[],[],[]]
    for d in range(6,33):
        bad,ts=test(d,q)
        for s,b in enumerate(bad):
            if b: failures[s].append((d,b))
    print("q",q,"d=6..32: failed dimension counts [original,monotone,cone]",
          [len(v) for v in failures],"first failure for each",[v[:1] for v in failures],
          flush=True)
```
