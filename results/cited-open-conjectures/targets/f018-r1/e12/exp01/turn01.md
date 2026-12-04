```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction

T = ((0,2),(2,4),(0,4),(4,6),(0,6),(6,8))
S = ((1,3),(3,5),(5,7),(1,7),(3,7),(1,8))
zero = (0,)*6

def crosses(x,y):
    a,b = x
    c,d = y
    return a<c<b<d or c<a<d<b

assert not any(crosses(x,y) for x in S for y in S)

@cache
def arc(a,b):
    if b==a+1 or (a,b)==(0,8):
        return {zero:1}
    if (a,b) in T:
        return {tuple(int(t==(a,b)) for t in T):1}
    k,l = next(t for t in T if crosses((a,b),t))
    ans = Counter()
    for c,d in ((k,l),(l,k)):
        left = arc(*sorted((a,c)))
        right = arc(*sorted((b,d)))
        for x,v in left.items():
            for y,w in right.items():
                z = tuple(x[i]+y[i]-int(T[i]==(k,l)) for i in range(6))
                ans[z] += v*w
    return dict(ans)

arcs = [arc(*s) for s in S]

def ptolemy(powers):
    mins = [[min(x[i] for x in P) for i in range(6)] for P in arcs]
    span = [sum(k*(max(x[i] for x in P)-u[i])
                for k,P,u in zip(powers,arcs,mins)) for i in range(6)]
    radix = max(span)+2
    unit = [radix**i for i in range(6)]
    bias = [sum(k*u[i] for k,u in zip(powers,mins)) for i in range(6)]
    poly = {0:1}
    for k,P,u in zip(powers,arcs,mins):
        terms = [(sum((x[i]-u[i])*unit[i] for i in range(6)),v)
                 for x,v in P.items()]
        for _ in range(k):
            nxt = defaultdict(int)
            for x,v in poly.items():
                for y,w in terms:
                    nxt[x+y] += v*w
            poly = nxt
    for x,v in poly.items():
        yield tuple(bias[i]+(x//unit[i])%radix for i in range(6)),v

@cache
def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0

@cache
def terms(powers,alpha,gamma):
    A,m,n,B,C,F = powers
    ans = Counter()
    for j,b,c in product(range(min(m,4)+1),range(min(B,4)+1),range(min(C,4)+1)):
        f = 4-j-b-c
        if not 0<=f<=F:
            continue
        base = ch(m,j)*ch(B,b)*ch(C,c)*ch(F,f)
        for lb,lc,lf in product(range(b+1),range(c+1),range(f+1)):
            p = gamma-j-lb-lc-lf
            if not 0<=p<=n:
                continue
            v = base*ch(b,lb)*ch(c,lc)*ch(f,lf)*ch(n,p)
            for h in range(j+c+1):
                r = alpha+h-4
                if not 0<=r<=A:
                    continue
                W3,W4,W5 = n-p+m-j,A-r+B-b+F-f,p+B-b+lb+C-c+lc
                assert min(W3,W4,W5)>=0
                ans[p,W3,W4,j+c,W5] += v*ch(j+c,h)*ch(A,r)
    return list(ans.items())

def entry(powers,loads,i):
    A,m,n,B,C,F = powers
    alpha,beta,gamma,delta,eps = loads
    assert gamma+delta-n==4
    return sum(v*ch(s,i-p)*ch(t,i+beta-m-n-C+jc)*ch(u,i+eps-m-n)
               for (p,s,t,jc,u),v in terms(powers,alpha,gamma))

controls = [(1,1,1,1,1,2),(1,2,2,1,2,3),(2,1,2,2,2,2),
            (1,1,1,0,0,5),(2,0,2,0,0,5),(1,2,0,0,0,5),
            (0,2,1,0,2,4),(1,1,2,0,3,3),(2,3,2,1,1,2)]
patterns = Counter()
best = None
for powers in controls:
    A,m,n,B,C,F = powers
    offset = (-A-B-F,-A-m-n-C,A,-m-n,0,-n-B-C)
    rows = defaultdict(dict)
    for x,v in ptolemy(powers):
        alpha,bx,cx,gamma,ex,delta = (a-b for a,b in zip(x,offset))
        if gamma+delta-n!=4:
            continue
        beta = delta-alpha-cx
        eps = ex+gamma+delta
        i = bx-beta
        pools = (m+n-gamma,A+B+F-alpha,B+C+n-delta)
        if min(pools)>=0:
            continue
        assert 0<=i<=m+n
        rows[alpha,beta,gamma,delta,eps][i] = v
    checked = triples = 0
    for loads,row in rows.items():
        alpha,beta,gamma,delta,eps = loads
        seq = [entry(powers,loads,i) for i in range(m+n+1)]
        assert seq==[row.get(i,0) for i in range(m+n+1)], (powers,loads,seq,row)
        checked += len(seq)
        pools = (m+n-gamma,A+B+F-alpha,B+C+n-delta)
        for i in range(1,m+n):
            L,M,R = seq[i-1:i+2]
            if not L*R:
                continue
            triples += 1
            patterns[tuple(min(t,0) for t in pools)] += 1
            ratio = Fraction(M*M,L*R)
            center = tuple(a+b for a,b in zip(offset,
                 (alpha,i+beta,-alpha-beta+delta,gamma,eps-gamma-delta,delta)))
            item = (ratio,powers,center,loads,i,(L,M,R),pools)
            if best is None or item<best:
                best = item
            if M*M<L*R:
                print("INDEPENDENTLY VERIFIED FAILURE",item,flush=True)
                raise SystemExit
    print("control",powers,"negative rows",len(rows),"entries",checked,
          "positive-endpoint triples",triples,flush=True)
print("negative-size patterns for positive endpoints",sorted(patterns.items()))
print("least full ratio; powers, Laurent center, loads, i, triple, pools:",best)
```
