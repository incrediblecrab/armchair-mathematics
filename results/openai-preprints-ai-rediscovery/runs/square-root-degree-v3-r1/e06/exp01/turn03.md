```python
from math import comb, isqrt
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
from itertools import product
from sympy import Matrix

def degree(v):
    d = -1
    while v:
        if v[0]:
            d0 = len(v)
            break
        v0 = None
        break
    ans = -1
    for i in range(len(v)):
        if v[0]:
            ans = i
        v = [y-x for x,y in zip(v,v[1:])]
    return ans

@lru_cache(None)
def axis(n):
    # Least degree of a symmetric Boolean slice with nonzero singleton sum.
    # Meet the zero forward-difference equations in the middle on its 0/1 table.
    gain = [comb(n,k)*(n-2*k) for k in range(n+1)]
    for d in range(1,n+1):
        col = [tuple((-1)**(j-k)*comb(j,k) if k<=j else 0
                     for j in range(d+1,n+1)) for k in range(n+1)]
        def half(lo,hi):
            H = [((0,)*(n-d),0)]
            for k in range(lo,hi):
                H += [(tuple(x+y for x,y in zip(z,col[k])),a+gain[k]) for z,a in H]
            return H
        L = {}
        m = (n+1)//2
        for z,a in half(0,m):
            L[z] = max(L.get(z,a),a)
        if any((v:=L.get(tuple(-x for x in z))) is not None and v+a>0
               for z,a in half(m,n+1)):
            assert sum(map(abs,gain))**2 <= 4**n*d
            return d

def topcap(p,q):
    # A hit with both gains nonzero needs G(t)^2 > axis(q), axis(p)*t^2.
    # Restrict to an outward-rounded interval before bounding the top-mode degree.
    N = 2**(p+q)
    mass = defaultdict(int)
    for k in range(q+1):
        for l in range(p+1):
            mass[abs(q-2*k),abs(p-2*l)] += comb(q,k)*comb(p,l)
    def g(t):
        return F(sum(w*max(s*t.denominator,u*t.numerator)
                     for (s,u),w in mass.items()),N*t.denominator)
    lo = F(0)
    while g(lo+F(1,32))**2 <= axis(q):
        lo += F(1,32)
    hi = F(1)
    while g(hi)**2 > axis(p)*hi**2:
        hi *= 2
    if hi <= lo:
        return -1
    cuts = sorted({lo,hi}|{F(s,u) for s,u in mass if u and lo<F(s,u)<hi})
    best = None
    for x,y in zip(cuts,cuts[1:]):
        mid=(x+y)/2
        a=F(sum(s*w for (s,u),w in mass.items() if s>=u*mid),N)
        b=F(sum(u*w for (s,u),w in mass.items() if s<u*mid),N)
        points=[x,y]
        if b*b<p:
            points.append(max(x,min(y,a*b/(p-b*b))))
        val=max((a+b*t)**2-p*t*t for t in points)
        best=val if best is None else max(best,val)
    return min(q,(best.numerator-1)//best.denominator)

def polys(q,d,R):
    n=q+1
    if d<0:
        yield (0,)*n
        return
    if not d:
        for c in range(-R,R+1):
            yield (c,)*n
        return
    rows=[]
    for j in range(1,d+1):
        v=[comb(k,j) for k in range(n)]
        rows.append([n*x-sum(v) for x in v])
    M,U=Matrix(rows).lll_transform()
    assert U*Matrix(rows)==M and abs(U.det())==1
    B=[[int(x) for x in M.row(i)] for i in range(d)]
    orth=[]; norm=[]; mu=[[F(0)]*d for _ in range(d)]
    for i,b in enumerate(B):
        v=list(map(F,b))
        for j in range(i):
            mu[i][j]=sum(x*y for x,y in zip(b,orth[j]))/norm[j]
            v=[x-mu[i][j]*y for x,y in zip(v,orth[j])]
        orth.append(v); norm.append(sum(x*x for x in v))
    coef=[0]*d
    def visit(i,left):
        if i<0:
            w=[sum(k*b[j] for k,b in zip(coef,B)) for j in range(n)]
            assert all((x-w[0])%n==0 for x in w)
            h=[(x-w[0])//n for x in w]
            for c in range(-R-min(h),R-max(h)+1):
                yield tuple(x+c for x in h)
            return
        c=-sum((coef[k]*mu[k][i] for k in range(i+1,d)),F(0))
        v=left/norm[i]
        s=isqrt(v.numerator*c.denominator**2//v.denominator)
        for k in range(-((s-c.numerator)//c.denominator),
                       (s+c.numerator)//c.denominator+1):
            coef[i]=k
            yield from visit(i-1,left-(k-c)**2*norm[i])
    yield from visit(d-1,F(n**3*R**2))

@lru_cache(None)
def costcuts(cost):
    return {F(0)}|{F(j-k,b-a) for j,a in cost for k,b in cost
                    if a!=b and F(j-k,b-a)>0}

def could_hit(A,B,N,cost):
    if A<=0 or B<=0:
        return False  # each gain alone is bounded by the corresponding axis cost
    for s in costcuts(cost):
        v=N*N*max(j+i*s for j,i in cost)-A*A-B*B*s
        if v<0 or (2*A*B)**2*s>v*v:
            return True
    for j,i in cost:
        if j*i and i*A*A+j*B*B>N*N*i*j:
            s=F(B*j,A*i)**2
            if j+i*s==max(k+l*s for k,l in cost):
                return True
    return False

def run(p,q):
    # Group small-block slice types by their top difference. Upper-bound
    # gains for a fixed difference sequence via the exact row-wise support
    # function. No compatibility restrictions on lower mixed modes are needed
    # if this upper bound already fails the hit test.
    by=defaultdict(set)
    for u in product((0,1),repeat=p+1):
        h=sum((-1)**(p-l)*comb(p,l)*z for l,z in enumerate(u))
        m=sum(comb(p,l)*(2*z-1) for l,z in enumerate(u))
        b=sum(comb(p,l)*(p-2*l)*(2*z-1) for l,z in enumerate(u))
        by[h].add((m,b))
    @lru_cache(None)
    def row(k,h):
        pts={(comb(q,k)*(q-2*k)*m,comb(q,k)*b) for m,b in by[h]}
        a,b=max(pts)
        start=(a,b)
        events=[]
        while any(y>b for x,y in pts):
            r=min(F(a-x,y-b) for x,y in pts if y>b)
            y,x=max((y,x) for x,y in pts if a+b*r==x+y*r)
            events.append((r,x-a,y-b))
            a,b=x,y
        return start,events,max(x for x,y in pts),max(y for x,y in pts)
    d=topcap(p,q)
    N=2**(p+q)
    checked=rect=left=0
    first=None
    for h in polys(q,d,2**(p-1)):
        if any(v not in by for v in h):
            continue
        checked+=1
        e=degree(h)
        cost=((axis(q),0),(0,axis(p)))+(((e,p),) if e>=0 else ())
        rows=[row(k,v) for k,v in enumerate(h)]
        if not could_hit(sum(r[2] for r in rows),sum(r[3] for r in rows),N,cost):
            continue
        rect+=1
        A=sum(r[0][0] for r in rows); B=sum(r[0][1] for r in rows)
        events=defaultdict(lambda:[0,0])
        for _,ee,_,_ in rows:
            for t,a,b in ee:
                events[t][0]+=a; events[t][1]+=b
        hit=could_hit(A,B,N,cost)
        for t,(a,b) in sorted(events.items()):
            A+=a; B+=b
            if could_hit(A,B,N,cost):
                hit=True
                break
        if hit:
            left+=1
            if first is None:
                first=h
    print(f"{p}+{q}: axes={axis(p),axis(q)} dtop<={d} top sequences={checked}"
          f" rectangle survivors={rect} envelope survivors={left}",
          ("first="+str(first)) if first else "EXCLUDED",flush=True)

for p in (2,3,4):
    for q in range(12-p,25-p):
        run(p,q)
```
