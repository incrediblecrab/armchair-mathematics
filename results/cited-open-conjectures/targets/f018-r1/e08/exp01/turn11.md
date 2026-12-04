```python
from collections import defaultdict
from functools import cache
from itertools import product
from math import comb, factorial
from fractions import Fraction

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def direct(case,r):
    words = (("", "a", "u", "au", "ut"), ("", "c", "s", "su"),
             ("", "a", "t", "c", "ca", "ct", "st"), ("", "a", "t", "st"),
             ("", "u", "ut"))
    W = {(0,)*5:1}
    for words1,p in zip(words,(*case,r)):
        steps = [tuple(w.count(v) for v in "acust") for w in words1]
        for _ in range(p):
            V = defaultdict(int)
            for x,v in W.items():
                for step in steps:
                    V[tuple(i+j for i,j in zip(x,step))] += v
            W = V
    return W

def add(out,key,val):
    if val:
        out[key]=val

# m=0. Two complementary charts. The first is chosen if h-r<=A;
# otherwise h<=A+r+G-i on support implies i<G, so G+l-i>=0.
# Pull out C(N,k) in both charts.
def no_s(case,r,i,k,l,h,chart):
    A,D,E,F=case
    G=E+F
    out={}
    if chart=="t-first":
        for v in range(max(0,h-G),min(l,h,A+r)+1):
            for p in range(max(0,v-A),min(r,v)+1):
                add(out,(r-p,r-v),
                    C(A,v-p)*C(r,p)*C(A+r-v,l-v)*C(G,h-v)*C(A+G-h+p,i))
    else:
        for p in range(max(0,l-r),min(A,l)+1):
            for q in range(max(0,i-G-p),min(i,A-p)+1):
                add(out,(p,-q),C(A,p)*C(r,l-p)*C(A-p,q)
                    *C(G+p,i-q)*C(G+l-i+q,h))
    return out

# i=0. Allocate c first; this removes the m<=D+E restriction.
# The ONLY possibly convex factorial ratio involving b has constant
# offset G+l-m. Thus the chart works for every m<=G+l.
def no_a(case,r,k,l,m,h):
    A,D,E,F=case
    G,n=E+F,A+r
    out={}
    for d in range(max(0,k-E),min(k,D)+1):
        for g in range(max(0,m-G+k-d),min(m,D-d)+1):
            pre=C(D,d)*C(E,k-d)*C(D-d,g)*C(G-k+d,m-g)
            for b in range(max(0,l-n),min(l,g)+1):
                add(out,(d,-g,-b),pre*C(g,b)*C(n,l-b)
                    *C(G-m+g+l-b,h-m+g))
    return out

def no_a_weight(case,r,k,l,m,h,key):
    A,D,E,F=case
    G,n=E+F,A+r
    d,ng,nb=key
    g,b=-ng,-nb
    top=factorial(A+r)*factorial(D)*factorial(E)*factorial(G-k+d)*factorial(G-m+g+l-b)
    args=(r,E-k+d,g-b,d,k-d,D-d-g,m-g,G-k+d-m+g,
          b,l-b,n-l+b,h-m+g,G+l-b-h)
    den=1
    for v in args:
        den*=factorial(v)
    return Fraction(top,den)

# For i=0,F=0 all unmarked D/E slots admit c, so factor C(D+E-m,k).
# P(u,t)=ut P(1/t,1/u) exchanges the two optional slot types:
# (D,E,m,l,h) -> (E,D,D+E-m,n+E-h,n+D-l), n=A+r.
# Both l' and h'-r are fixed along the row. When m>G+l the reversed
# chart's offset D+l'-(D+E-m) is nonnegative.
def reversible(case,r,k,l,m,h,reverse):
    A,D,E,F=case
    assert F==0
    n=A+r
    if reverse:
        D,E,m,l,h=E,D,D+E-m,n+E-h,n+D-l
    out={}
    for g in range(max(0,m-E),min(D,m)+1):
        for b in range(max(0,l-n),min(l,g)+1):
            add(out,(-g,-b),C(D,g)*C(E,m-g)*C(g,b)*C(n,l-b)
                *C(E-m+g+l-b,h-m+g))
    return out

def check_pairs(L,M,R,r):
    for x,v in L.items():
        for y,w in R.items():
            lo=tuple((a+b)//2 for a,b in zip(x,y))
            hi=tuple(a+b-q for a,b,q in zip(x,y,lo))
            assert (r+1)*M.get(lo,0)*M.get(hi,0)>=r*v*w,(x,y,lo,hi,r)
    return len(L)*len(R)

cases=[(3,3,4,0),(0,6,2,0),(1,8,2,0),(1,2,6,0),
       (2,1,2,4),(1,5,1,2),(0,5,3,1),(3,2,4,2)]
for case in cases:
    A,D,E,F=case
    N,G=D+E,E+F
    W=[direct(case,r) for r in range(7)]
    stats=defaultdict(lambda:[0,0])
    for r in range(1,6):
        for (i,k0,l,m,h0),left in W[r-1].items():
            k,h=k0+1,h0+1
            right=W[r+1].get((i,k+1,l,m,h+1))
            if not right or (m and i):
                continue
            actual=[W[r+j].get((i,k+j,l,m,h+j),0) for j in (-1,0,1)]
            if m==0:
                chart="t-first" if h-r<=A else "u-first"
                assert chart=="t-first" or G+l>=i
                ts=[no_s(case,r+j,i,k+j,l,h+j,chart) for j in (-1,0,1)]
                assert [sum(t.values())*C(N,k+j) for t,j in zip(ts,(-1,0,1))]==actual
                st=stats["m=0 "+chart]
                st[0]+=1
                st[1]+=check_pairs(*ts,r)
            if i==0 and m<=G+l:
                ts=[no_a(case,r+j,k+j,l,m,h+j) for j in (-1,0,1)]
                assert [sum(t.values()) for t in ts]==actual
                for j,t in zip((-1,0,1),ts):
                    assert all(no_a_weight(case,r+j,k+j,l,m,h+j,key)*factorial(r+j)==w
                               for key,w in t.items())
                st=stats["i=0 c-first"]
                st[0]+=1
                st[1]+=check_pairs(*ts,r)
            if i==0 and F==0:
                rev=m>G+l
                ts=[reversible(case,r+j,k+j,l,m,h+j,rev) for j in (-1,0,1)]
                assert [C(N-m,k+j)*sum(t.values()) for j,t in zip((-1,0,1),ts)]==actual
                if rev:
                    assert m-E+A+r+E-h>=0
                st=stats["i=F=0 reversed" if rev else "i=F=0 forward"]
                st[0]+=1
                st[1]+=check_pairs(*ts,r)
    print("A,D,E,F",case,"positive endpoint joins, latent midpoint pairs:",dict(stats),flush=True)
```
