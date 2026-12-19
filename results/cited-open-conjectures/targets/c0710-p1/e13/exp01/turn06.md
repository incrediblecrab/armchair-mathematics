```python
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from collections import Counter
from sympy import primerange

M = (0,5,7,12,16,21,25,40,51,52,55,57,62,69)
A = set(M)
bounds = [(4,3),(10,4),(15,5),(22,6),(26,7),(35,8),(40,9),(51,10),(52,11)]
print("L, bound, maximum over all index strides:")
for L,k in bounds:
    peak = max(sum(b+h*j in A for j in range(L))
               for h in range(1,70) for b in range(70))
    assert peak <= k
    print(L,k,peak)

def unit_step_test(I,m):
    sq = {j*j%m for j in range(m)}
    return [(q,a) for q in range(m) if gcd(q,m)==1 for a in range(m)
            if all((a+i*q)%m in sq for i in I)]

q8 = [(q,a) for q in range(8) for a in range(8) if gcd(gcd(a,q),8)==1
      and all((a+i*q)%8 in {0,1,4} for i in M)]
print("primitive (q,a) residues modulo 8:",q8)
assert q8 == [(0,1)]
forced = []
for p in primerange(3,252):
    sq = {j*j%p for j in range(p)}
    if not any(all((t+i)%p in C for i in M)
               for C in (sq,{0}|(set(range(p))-sq)) for t in range(p)):
        forced.append(p)
W = 8*prod(forced)
print("mandatory divisor of primitive q:",W,"odd prime count:",len(forced))

# Exercise the common-parameter test with candidates that actually meet
# the mandatory divisor, rather than only testing small quartet slopes.
# At offsets 0,u,v use the line s=1+((v+U)/u)(r-1) on
# v(r^2-1)=u(s^2-1). Clearing denominators supplies three integer roots.
B = W*lcm(*range(1,70))**2
pairs = set()
trips = 0
for b,c,d in combinations(M,3):
    u,v = c-b,d-b
    if gcd(u,v)!=1:
        continue
    trips += 1
    for k in range(1,33):
        U = -k*B
        z = v*u-(v+U)**2
        y = z+2*u*U
        x = z+2*(v+U)*U
        g = gcd(z,y,x)
        z,y,x = z//g,y//g,x//g
        q,rr = divmod(y*y-z*z,u)
        assert not rr and x*x == z*z+v*q
        a = z*z-b*q
        assert q>168 and gcd(a,q)==1 and q%W==0
        pairs.add((q,a))
hist = Counter()
for q,a in pairs:
    hits = tuple((i,isqrt(a+i*q)) for i in M
                 if a+i*q>=0 and isqrt(a+i*q)**2==a+i*q)
    hist[len(hits)] += 1
    if len(hits)==14:
        print("COUNTEREXAMPLE:",70,q,a,hits)
print("primitive triples, distinct large (q,a), exact common-hit histogram:",
      trips,len(pairs),sorted(hist.items()))
qmin,amin = min(pairs)
print("range of decimal digit counts of positive steps:",
      len(str(qmin)),len(str(max(q for q,a in pairs))))
print("smallest-step candidate hit indices:",
      [i for i in M if isqrt(amin+qmin*i)**2==amin+qmin*i])
```
