```python
from fractions import Fraction as Q
from itertools import combinations_with_replacement as cwr
from math import comb, gcd, lcm, prod
from functools import reduce
from sympy import Poly, Rational, Symbol, interpolate

def rows(f, g, d):
    N = f + g + d
    lam = list(range(N, g, -1))
    mu = list(range(f, 0, -1)) + [0]*d
    return [tuple(range(i+b, i+a)) for i, (a,b) in enumerate(zip(lam,mu), 1)]

def A(f, g, d, t):
    return prod(Q(t+j-i-1, j-i) for i in range(1,f+1)
                for j in range(f+d+1,f+d+g+1))

def ideal_samples(f, g, d):
    cells = [(i,j) for i,row in enumerate(rows(f,g,d),1) for j in row]
    bit = {c:1<<k for k,c in enumerate(cells)}
    pred = [bit.get((i-1,j),0) | bit.get((i,j-1),0) for i,j in cells]
    states, ix = [0], {0:0}
    edges = [[] for _ in cells]
    for src, I in enumerate(states):
        for k, need in enumerate(pred):
            b = 1<<k
            if I & b or I & need != need:
                continue
            J = I | b
            if J not in ix:
                ix[J] = len(states)
                states.append(J)
            edges[k].append((src,ix[J]))
    # One row-major sweep extends an ideal to each containing ideal exactly once.
    v = [1]+[0]*(len(states)-1)
    top = ix[(1<<len(cells))-1]
    result = [v[top]]
    for t in range(1,len(cells)+1):
        for bucket in edges:
            for src,dst in bucket:
                v[dst] += v[src]
        result.append(v[top])
    print("ideal states, cover edges:", len(states), sum(map(len,edges)))
    return result

f,g,d = start = (4,9,3)
omega = ideal_samples(*start)
m = len(omega)-1
D = d*(f+g)+d*(d+1)//2
H = [v/A(*start,t) for t,v in enumerate(omega)]
L = sum((-1)**(t-1)*Q(comb(m,t)*omega[t],t) for t in range(1,m+1))
assert L == Q(52016753,4247163320400)
assert L == A(*start,0)*sum((-1)**(t-1)*comb(D,t)*H[t]/t for t in range(1,D+1))
print("start cell counts", omega[:5], "H(0..4)", list(map(str,H[:5])), "L", L)

# Compress all 45 quotient evaluations using the paired roots from turn 1.
def B(t):
    return (2*t+17)*t*(t+17)*(t+1)*(t+16)*prod((t+k)**2 for k in range(2,16))
x = Symbol("x")
p = Poly(interpolate([(t*(t+17), Rational(H[t].numerator,H[t].denominator*B(t)))
                      for t in range(1,8)],x),x)
den = lcm(*(int(c.q) for c in p.all_coeffs()))
a = [int(c*den) for c in reversed(p.all_coeffs())]
content = reduce(gcd,a)
a = [v//content for v in a]
def C(u):
    return sum(v*u**i for i,v in enumerate(a))
assert all(H[t] == Q(B(t)*C(t*(t+17)),B(1)*C(18)) for t in range(m+1))
print("start primitive C ascending", a, "verified H(t) for t=0..",m)

def row_count(f,g,d,t):
    # Enumerate weak rows and impose the column comparisons on their overlap.
    rr = rows(f,g,d)
    dp = {r:1 for r in cwr(range(t),len(rr[0]))}
    for above,below in zip(rr,rr[1:]):
        offset = below[0]-above[0]
        u = [(r[offset:],v) for r,v in dp.items()]
        dp = {s:sum(v for r,v in u if all(a<=b for a,b in zip(r,s)))
              for s in cwr(range(t),len(below))}
    return sum(dp.values())

def pinned_count(f,g,d,t):
    N = f+g+d
    pairs = [(i,j) for j in range(N) for i in range(j)]
    num = 0
    for free in cwr(range(t),d):
        y = (0,)*f + free + (t-1,)*g
        num += prod(y[j]-y[i]+j-i for i,j in pairs)
    den = prod(j-i for i,j in pairs)
    assert num % den == 0
    return num//den

checked = 0
for f in range(1,10):
    for g in range(f+1,11):
        for d in (2,3,4):
            if f+g+d < 11:
                continue
            p = (f,g,d)
            for t in ((2,3,4) if p in (start,(9,10,4)) else (2,3)):
                n = row_count(*p,t)
                assert n == pinned_count(*p,t)
                checked += 1
                if p == (9,10,4):
                    print("minimum",p,"t",t,"Omega",n,"H",n/A(*p,t))
print("direct skew-row counts matching pinned-diagonal counts:",checked)
```
