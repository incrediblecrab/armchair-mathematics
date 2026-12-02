```python
from functools import cache
from math import comb, gcd
from fractions import Fraction
from time import monotonic

# Enlarge the rank-six search to arbitrary truncated direct sums of uniforms.
# In U_{d,d+b}, expand in binom(b,h). A marked block (d,h), h>0,
# contributes binom(d,l-h) on first dropping to rank l<d, or retains
# its mark if still full. An unmarked block is Boolean on d free points.
@cache
def bracket(j):
    return tuple((-1)**i * comb(j-i,i) for i in range(j//2+1))

@cache
def mulw(g,j):
    w = bracket(j)
    out = [0]*(len(g)+len(w)-1)
    for i,a in enumerate(g):
        for k,b in enumerate(w):
            out[i+k] += a*b
    return tuple(out)

def extend(trans, block, cap):
    d,h = block
    out = {}
    for (l,held),v in trans.items():
        if l+d < cap:
            key = (l+d,held+(block,))
            out[key] = out.get(key,0)+v
        for j in range(h,min(d,cap-l)):
            key = (l+j,held)
            out[key] = out.get(key,0)+v*comb(d,j-h)
    return out

@cache
def full(p,marks):
    r = p+sum(d for d,h in marks)
    if r==0: return (1,)
    T = {(0,()):1}
    for b in marks: T = extend(T,b,r)
    ans = [0]*(r//2+1)
    for (l,held),v in T.items():
        free = l-sum(d for d,h in held)
        for u in range(min(p,r-1-l)+1):
            gap = r-l-u
            a = v*comb(p,u)*(1 if gap%2 else -1)
            for i,c in enumerate(mulw(full(free+u,held),gap)):
                ans[i] += a*c
    return tuple(ans)

def newton_rows(r,marks,T):
    # Coefficient in H* of prod_i binom(b_i,h_i). There are p free
    # points from unmarked blocks; expand in binom(p-p0,v), p>=p0.
    # Propositions 4.6-4.7 give the gap weights for full() and here.
    p0 = max(0,r-sum(d for d,h in marks))
    deg = r-1-sum(h for d,h in marks)
    D = (r-1)//2+1
    raw = [[0]*D for _ in range(deg+1)]
    for (l,held),v in T.items():
        free = l-sum(d for d,h in held)
        for u in range(r-l):
            gap = r-l-u
            a = v*(1 if gap%2 else -1)
            for i,c in enumerate(mulw(full(free+u,held),gap-1)):
                raw[u][i] += a*c
    return [tuple(sum(comb(p0,j)*raw[u+j][i]
                      for j in range(min(p0,deg-u)+1)) for i in range(D))
            for u in range(deg+1)]

def sign(g,t):
    n,b = -t.numerator,t.denominator
    x,p = g[-1],1
    for a in g[-2::-1]:
        p *= b
        x = x*n+p*a
    return (x>0)-(x<0)

def test(r):
    # A block of rank >=r can be replaced by d+b free points: no
    # proper flat reaches its full block. Thus d=2,...,r-1 suffice.
    types = [(d,h) for h in range(1,r-1) for d in range(h+1,r)]
    root = {(0,()):1}
    base = newton_rows(r,(),root)[0]
    if r==6:
        assert base == (1,52,136)
        inc = newton_rows(r,((2,1),),extend(root,(2,1),r))[0]
        a,b,c = (x+y for x,y in zip(base,inc))
        assert b*b-4*a*c==6225
    basis = {}
    count = rows = 0
    def visit(marks,T,start,left):
        nonlocal count,rows
        count += 1
        for j,g in enumerate(newton_rows(r,marks,T)):
            rows += 1
            q = gcd(*g)
            if q:
                key = tuple(a//q for a in g)
                if key not in basis: basis[key] = (marks,j)
        for i in range(start,len(types)):
            d,h = types[i]
            if h>left: break
            visit(marks+(types[i],),extend(T,types[i],r),i,left-h)
    visit((),root,0,r-1)
    d = len(base)-1
    out = []
    endpoints = all(g[0]>=0 and g[-1]>=0 for g in basis)
    if endpoints:
        for e in range(-2*r-2,9):
            for j in range(32,64):
                t = Fraction(j,32)*Fraction(2)**e
                s = (-1)**(len(out)+1)
                if s*sign(base,t)>0 and all(s*sign(g,t)>=0 for g in basis):
                    out.append(t)
                    if len(out)==d-1: break
            if len(out)==d-1: break
    print("rank",r,"mark multisets",count,"rows",rows,"nonzero primitive rows",
          len(basis),"endpoints OK",endpoints,"strict base",base,
          "common separators at minus",list(map(str,out)),
          "certified all truncated sums of uniforms",len(out)==d-1 and endpoints,
          flush=True)
    if len(out)!=d-1:
        bad = next(((g,basis[g]) for g in basis if min(g)<0),None)
        print("first coefficient row with negative entry",bad,flush=True)

start = monotonic()
for r in range(5,11):
    if r>=10 and monotonic()-start>40: break
    test(r)
```
