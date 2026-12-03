```python
from math import isqrt
from fractions import Fraction
from functools import lru_cache
from collections import Counter, defaultdict

def folded(k, a, b):
    end = (k,) if k else ()
    return end + (1,)*a + (2,) + (1,)*(b+1) + end

def comet(n, h):
    return (h,) + (1,)*(n-2*h-1) + (h,) if h else (1,)*(n-1)

def above(w, p, d):
    # Number above x=p/sqrt(d); scale each leading minor by sqrt(d)^j.
    u, v, s, count = 1, p, 1, 0
    for weight in w:
        if v:
            t = 1 if v > 0 else -1
            count += s != t
            s = t
        u, v = v, p*v-weight*d*u
    return count + int(v != 0 and (v > 0) != (s > 0))

# On H_b take hub value 1, leaf values 1/Lambda, and handle values
# (k-1)^(-j/2). This strictly supersolves at the tip for Lambda=k/sqrt(k-1).
# Hence lambda2 <= r_b < Lambda. The two short limbs induce C(k,2a+3).
# Certify its Perron root exceeds Lambda + 1/(14*(k-1)^(a+1/2)).
pair_count = 0
for k in range(3, 64):
    t = k-1
    for a in range(1, (194-3*k)//3+1):
        q = 14*t**a
        assert above(comet(2*k+2*a+3,k), k*q+1, q*q*t) >= 1, (k,a)
        pair_count += 1
# For k<=2 the broom is a subtree of a two-leaf fork with a finite tail,
# whose radius is <2 (use value 1 along the tail and 1/2 on fork leaves).
# The full tree contains Y(2,2,3), independently of the handles.
assert above(folded(0,1,2),101,50**2) >= 1
print("lower-bound certificates:",pair_count,"short-comet signs; Y(2,2,3) > 101/50")

Q = 1 << 108
@lru_cache(None)
def gap(w):
    roots = []
    for rank in (1,2):
        l, r = 0, (3+2*isqrt(max(w)))*Q
        while r-l > 1:
            m = (r+l)//2
            if above(w,m,Q*Q) >= rank:
                l = m
            else:
                r = m
        roots.append((l,r))
    return roots[0][0]-roots[1][1], roots[0][1]-roots[1][0]

@lru_cache(None)
def best_comet(n):
    gs = [gap(comet(n,h)) for h in range((n-2)//2+1)]
    l,r = min(g[0] for g in gs), min(g[1] for g in gs)
    return l,r,tuple(h for h,g in enumerate(gs) if g[0] <= r)

M = {n:max((h-1)**(n-2*h-2) for h in range(3,(n-2)//2+1)) for n in range(8,200)}
total, skipped, scores = Counter(), Counter(), defaultdict(list)
for k in range(64):
    for a in range(1,(194-3*k)//3+1):
        den = 196*(k-1)**(2*a+1) if k>=3 else 2500
        for b in range(a+1,196-3*k-2*a):
            n = 3*k+2*a+b+4
            group = (k>=4,n>=21)
            total[group] += 1
            if M[n] > 100**2*den:
                skipped[group] += 1
                continue
            # The antisymmetric block has top r_a. Center deletion in the
            # symmetric block leaves radii r_b>r_a, so its second root >=r_a.
            l,r = gap(folded(k,a,b))
            L,R,hs = best_comet(n)
            assert L>0 and l>R, (k,a,b,n,l,r,L,R)
            scores[group].append((Fraction(l,R),Fraction(r,L),(k,a,b,n),hs,(l,r),(L,R)))

def scaled(I, scale):
    return I[0]*scale//Q, -(-I[1]*scale//Q)

for group in sorted(total):
    seq = sorted(scores[group])
    print("group (k>=4,n>=21)",group,"total",total[group],"screened >100",skipped[group],
          "direct strict losses",len(seq))
    if seq:
        v,u,arg,hs,A,B = seq[0]
        unique = (not skipped[group] or u<100) and all(u<i[0] for i in seq[1:])
        print("  closest certified unique:",unique,"triple/order",arg,"comet h",hs,
              "ratio *10^6 box",(int(10**6*v),-((-10**6*u)//1)),
              "tree/comet gap *2^72",scaled(A,1<<72),scaled(B,1<<72))
        for v,u,arg,hs,A,B in seq[1:4]:
            print("  next direct:",arg,hs,"ratio *10^3 floor",int(1000*v))
```
