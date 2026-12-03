```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from math import comb, factorial as fac, prod

# J(t) = 24^g g! prod_i (2t_i+1)!! <prod_i tau_{t_i}>_g.
@cache
def df(d):
    return prod(range(1, 2*d+2, 2))

@cache
def two(g):
    # Dijkgraaf (1-8): first form (1+x)24^g g! F_{g,2}(x,1).
    P = [Q(0)] * (3*g+1)
    for k in range(g+1):
        c = Q(12**k * fac(g), fac(g-k)*df(k))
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
    # Alternant coefficient for p_3^k s_(shift,shift,shift).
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
    # Closed three-point function in (3-23), Table 1:
    # 24^g g! F_{g,3} = H^{-1}(p_3^g + 6g p_3^{g-1} s_111).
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
    # GL3 interlacing formula for the Kostka multiplicity of weight t.
    a,b,_ = t
    return sum(c*max(0, min(h,a+b-l)-max(m,a+b-m,a,b)+1)
               for h,m,l,c in three_terms(g))

@cache
def J(t):
    n = len(t)
    g,r = divmod(sum(t)-n+3,3)
    assert t == tuple(sorted(t)) and not r and g>=0 and 2*g-2+n>0
    if g == 0:
        return fac(n-3)*prod(df(d) for d in t)//prod(fac(d) for d in t)
    if n == 1:
        return df(t[0])
    if n == 2:
        return two(g)[t[0]]
    if n == 3:
        return three(g,t)

    d, rest = t[0], t[1:]
    counts = Counter(rest)
    if d == 1:
        return 3*(2*g+n-3)*J(rest)
    merge = 0
    for e,m in counts.items():
        if d+e == 0:
            continue
        i = rest.index(e)
        u = tuple(sorted(rest[:i]+rest[i+1:]+(d+e-1,)))
        merge += m*(2*e+1)*J(u)
    if d == 0:
        return merge

    # Normalized DVV (1-22): the genus drop has weight 12g,
    # and each ordered labelled split has weight binom(g,h)/2.
    ans = merge
    mults = tuple(counts.items())
    groups = [[((e,)*j,(e,)*(m-j),comb(m,j)) for j in range(m+1)]
              for e,m in mults]
    ordered = 0
    for a in range(d-1):
        b = d-2-a
        ans += 12*g*J(tuple(sorted(rest+(a,b))))
        for choice in product(*groups):
            L = sum((x[0] for x in choice), ())
            h,rem = divmod(sum(L)-len(L)+a+2,3)
            if rem or not 0<=h<=g or 2*h-1+len(L)<=0:
                continue
            R = sum((x[1] for x in choice), ())
            if 2*(g-h)-1+len(R)<=0:
                continue
            m = prod(x[2] for x in choice)
            ordered += (m*comb(g,h)*J(tuple(sorted(L+(a,))))
                        *J(tuple(sorted(R+(b,)))))
    assert ordered%2 == 0
    return ans + ordered//2

def integral(t):
    t = tuple(sorted(t))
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

assert integral((1,1,1)) == Q(1,12)
for g in range(1,22):
    a = g
    b = 3*g-a
    assert integral((0,a,b)) == integral((a-1,b))+integral((a,b-1))
assert integral((2,)*5+(23,)) == Q(1397337221,594406696550400000)
assert integral((2,)*5+(26,)) == Q(1371572659,57063042868838400000)

for u,v in [(0,0),(1,0),(0,1),(1,1)]:
    L = (2,)*(5-u)+(3,)*u+(24-u,)
    R = (2,)*(5-v)+(3,)*v+(27-v,)
    t = tuple(sorted((2,)+L+R))
    assert len(t)==13 and sum(t)==73
    labels = prod(comb(n,Counter(L)[e]) for e,n in Counter(L+R).items())
    A,B = integral((0,)+L),integral((0,)+R)
    S = Q(labels,15)*A*B  # the two distinct genus orders remove the 1/2
    I = integral(t)
    print("raised-small flags:",(u,v),"parent:",t,"labels:",labels,flush=True)
    print("children:",A,B,"valuations:",v5(A),v5(B),flush=True)
    print("whole:",I,"identified split:",S,flush=True)
    print("valuations (whole,split,rest):",tuple(v5(x) for x in (I,S,I-S)),
          "5^12 times (whole,split,rest) mod 25:",
          tuple(residue(x,12) for x in (I,S,I-S)),flush=True)
```
