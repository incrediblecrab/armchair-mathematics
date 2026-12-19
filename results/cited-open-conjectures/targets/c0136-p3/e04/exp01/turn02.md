```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from math import comb, factorial as fac, prod

@cache
def df(d):
    return prod(range(1, 2*d+2, 2))

# J(t) = 24^g g! prod_i (2t_i+1)!! times the labelled integral.
@cache
def two(g):
    # (x+y)F_2 = exp((x^3+y^3)/24) *
    # sum_k (xy(x+y))^k / (4^k (2k+1)!!).
    # Thus scaling by 24^g g! gives 6^k, not 12^k.
    P = [Q(0)] * (3*g+1)
    for k in range(g+1):
        c = Q(6**k * fac(g), fac(g-k)*df(k))
        for i in range(g-k+1):
            for j in range(k+1):
                P[3*i+k+j] += c*comb(g-k,i)*comb(k,j)
    prev = 0
    out = []
    for a in range(3*g):
        prev = P[a]-prev
        z = prev*df(a)*df(3*g-1-a)
        assert z.denominator == 1
        out.append(z.numerator)
    assert prev == P[-1]
    return out

perms = [(p, (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)))
         for p in permutations(range(3))]

def character(z, shift, k):
    if k < 0:
        return 0
    ans = 0
    for p, sign in perms:
        w = [z[i]-(2-p[i]+shift) for i in range(3)]
        if min(w)>=0 and all(x%3==0 for x in w):
            ans += sign*(fac(k)//prod(fac(x//3) for x in w))
    return ans

@cache
def three_terms(g):
    # (3-23) and Table 1: apply H^{-1} to p_3^g + 6g p_3^{g-1}s_111.
    terms = []
    for l in range(g+1):
        for m in range(l, (3*g-l)//2+1):
            h = 3*g-l-m
            z = (h+2,m+1,l)
            c = character(z,0,g) + 6*g*character(z,1,g-1)
            if c:
                content = prod(2*j-2*i+3 for i,d in enumerate((h,m,l),1)
                               for j in range(1,d+1))
                terms.append((h,m,l,c*content))
    return terms

def three(g,t):
    a,b,_ = t
    return sum(c*max(0, min(h,a+b-l)-max(m,a+b-m,a,b)+1)
               for h,m,l,c in three_terms(g))

def sorted_t(t):
    return tuple(sorted(t))

@cache
def J(t):
    n = len(t)
    g,r = divmod(sum(t)-n+3,3)
    assert not r and g>=0 and 2*g-2+n>0
    if g == 0:
        return fac(n-3)*prod(df(d) for d in t)//prod(fac(d) for d in t)
    if n == 1:
        return df(t[0])
    if n == 2:
        return two(g)[t[0]]
    if n == 3:
        return three(g,t)

    d,rest = t[0],t[1:]
    if d == 1:
        return 3*(2*g+n-3)*J(rest)
    ans = 0
    for e,m in Counter(rest).items():
        if d+e:
            i = rest.index(e)
            ans += m*(2*e+1)*J(sorted_t(rest[:i]+rest[i+1:]+(d+e-1,)))
    if d == 0:
        return ans

    for a in range(d-1):
        ans += 12*g*J(sorted_t(rest+(a,d-2-a)))

    # Fix one labelled mark on the left. Swapping both components and
    # their node exponents accounts exactly for the DVV split factor 1/2.
    anchor = rest[-1]
    groups = [[((e,)*j,(e,)*(m-j),comb(m,j)) for j in range(m+1)]
              for e,m in Counter(rest[:-1]).items()]
    for choice in product(*groups):
        L = sum((x[0] for x in choice), ())+(anchor,)
        offset = sum(L)-len(L)+2
        for a in range((-offset)%3, d-1, 3):
            h = (offset+a)//3
            if not 0<=h<=g or 2*h-1+len(L)<=0 or 2*(g-h)-1+len(rest)-len(L)<=0:
                continue
            R = sum((x[1] for x in choice), ())
            ans += (prod(x[2] for x in choice)*comb(g,h)
                    *J(sorted_t(L+(a,)))*J(sorted_t(R+(d-2-a,))))
    return ans

def integral(t):
    t = sorted_t(t)
    g,r = divmod(sum(t)-len(t)+3,3)
    assert not r
    return Q(J(t),24**g*fac(g)*prod(df(d) for d in t))

def v5int(n):
    assert n
    v = 0
    while n%5 == 0:
        n //= 5
        v += 1
    return v

def v5(x):
    return v5int(x.numerator)-v5int(x.denominator) if x else float('inf')

def residue(x,k):
    z = x*5**k
    assert z.denominator%5
    return z.numerator*pow(z.denominator,-1,25)%25

assert integral((1,1)) == Q(1,24)
assert integral((1,1,1)) == Q(1,12)
for g in range(1,22):
    a,b = g,2*g
    assert integral((1,3*g-2)) == (2*g-1)*integral((3*g-2,))
    assert integral((0,a,b)) == integral((a-1,b))+integral((a,b-1))
assert integral((2,)*5+(23,)) == Q(1397337221,594406696550400000)
assert integral((2,)*5+(26,)) == Q(1371572659,57063042868838400000)
print("Closed bases, string, dilaton and both logged witnesses agree.",flush=True)

for u,v in [(0,0),(1,0),(0,1),(1,1)]:
    L = (2,)*(5-u)+(3,)*u+(24-u,)
    R = (2,)*(5-v)+(3,)*v+(27-v,)
    t = sorted_t((2,)+L+R)
    assert len(t)==13 and sum(t)==73
    labels = prod(comb(n,Counter(L)[e]) for e,n in Counter(L+R).items())
    A,B = integral((0,)+L),integral((0,)+R)
    S = Q(labels,15)*A*B
    print("flags", (u,v), "parent", t, "split multiplicity", labels,
          "children", A,B, "split", S, flush=True)
    I = integral(t)
    print("whole", I, "valuations (whole,split,rest)",
          tuple(v5(x) for x in (I,S,I-S)),
          "5^12 times (whole,split,rest) mod 25",
          tuple(residue(x,12) for x in (I,S,I-S)),flush=True)
```
