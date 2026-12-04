```python
from math import comb, factorial
from fractions import Fraction
from collections import defaultdict
from itertools import product

# At i=0 let g count 57's choosing s, f count 18's choosing st,
# and b count the g copies choosing su. The remaining m-g-f marks
# choose st in 17. This leaves n=A+r copies of P.
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def terms(A,D,E,F,r,k,l,m,h):
    N,G,n = D+E,E+F,A+r
    out = {}
    for g in range(min(m,D)+1):
        for f in range(max(0,m-g-E),min(F,m-g)+1):
            v = C(D,g)*C(E,m-g-f)*C(F,f)*C(N-m+f,k)
            if not v:
                continue
            for b in range(max(0,l-n),min(g,l)+1):
                w = v*C(g,b)*C(n,l-b)*C(G+l-m+g-b,h-m+g)
                if w:
                    out[-g,-b,f] = w
    return out

def factorized(A,D,E,F,r,k,l,m,h,point):
    ng,nb,f = point
    g,b = -ng,-nb
    N,G,n = D+E,E+F,A+r
    # After division by r!, all arguments except the following factorial
    # ratios are constant translates of a node or difference of nodes
    # in {0,r,-g,-b,f}, when k-r and h-r are fixed.
    offset1,offset2 = N-m,G+l-m
    num = factorial(D)*factorial(E)*factorial(F)*factorial(n)
    num *= factorial(offset1+f)*factorial(offset2+g-b)
    den = factorial(r)*factorial(f)*factorial(g-b)
    for v in (k,D-g,m-g-f,E-m+g+f,F-f,b,l-b,n-l+b,
              N-m+f-k,h-m+g,G+l-h-b):
        den *= factorial(v)
    return Fraction(num,den)

def direct(A,D,E,F,r):
    # Axes (c,u,s,t), elementary multiplication without allocating marks.
    T = (("", "u", "ut"), ("", "c", "s", "su"),
         ("", "c", "t", "ct", "st"), ("", "t", "st"))
    W = {(0,0,0,0):1}
    for words,p in zip(T,(A+r,D,E,F)):
        steps = [tuple(w.count(v) for v in "cust") for w in words]
        for _ in range(p):
            V = defaultdict(int)
            for key,coef in W.items():
                for step in steps:
                    V[tuple(x+y for x,y in zip(key,step))] += coef
            W = V
    return W

def experiment(case):
    A,D,E,F = case
    tables = []
    points = 0
    joins = [0,0]
    pairtests = [0,0]
    failures = [0,0]
    first = [None,None]
    for r in range(6):
        actual = direct(*case,r)
        tab = {}
        for k,l,m,h in product(range(D+E+1),range(A+r+D+1),
                               range(D+E+F+1),range(A+r+E+F+1)):
            t = terms(*case,r,k,l,m,h)
            assert sum(t.values()) == actual.get((k,l,m,h),0)
            for p,w in t.items():
                assert factorized(*case,r,k,l,m,h,p)*factorial(r) == w
                points += 1
            if t:
                tab[k,l,m,h] = t
        tables.append(tab)
        if r < 2:
            continue
        left,mid,right = tables[-3:]
        for (k,l,m,h),L in left.items():
            R = right.get((k+2,l,m,h+2))
            if not R:
                continue
            M = mid.get((k+1,l,m,h+1),{})
            outside = int(m>D+E or m>E+F+l)
            joins[outside] += 1
            for p,v in L.items():
                for q,w in R.items():
                    lo = tuple((x+y)//2 for x,y in zip(p,q))
                    hi = tuple(x+y-z for x,y,z in zip(p,q,lo))
                    lhs = r*M.get(lo,0)*M.get(hi,0)
                    rhs = (r-1)*v*w
                    pairtests[outside] += 1
                    if lhs < rhs:
                        failures[outside] += 1
                        if first[outside] is None:
                            first[outside] = (r-1,(k+1,l,m,h+1),p,q,lo,hi,lhs,rhs)
    assert failures[0] == 0
    print(case,"factorial weights checked",points,
          "joins / midpoint pairs / violations (inside,outside)",
          joins,pairtests,failures,"first outside",first[1],flush=True)

for case in [(2,2,2,2),(1,3,2,1),(3,1,2,4),(1,4,1,2),(2,2,0,4)]:
    experiment(case)
```
