```python
from functools import cache
from fractions import Fraction
from math import comb

@cache
def gb(q,n,k):
    if not 0 <= k <= n: return 0
    if k in (0,n): return 1
    return gb(q,n-1,k-1) + q**k*gb(q,n-1,k)

def full_flags(q):
    f = []
    for m in range(16):
        js = [i for i in range(1,5) if m >> (i-1) & 1]
        if not js:
            f.append(1)
            continue
        a = js[0]
        v = q**(4-a)*gb(q,3,a-1)
        for j,k in zip(js,js[1:]):
            v *= gb(q,4-j,k-j)
        f.append(v)
    return f

@cache
def vertices(q,r):
    n = r-1
    full = full_flags(q)
    C = [[0]*16 for _ in range(n//2+1)]
    for J in range(1<<n):
        js = [i for i in range(1,r) if J >> (i-1) & 1] + [r]
        su = [1]*len(js)
        for i in reversed(range(len(js)-1)):
            j,k = js[i:i+2]
            su[i] = gb(q,r-j,k-j)*su[i+1]
        a = js[0]
        terms = [(0,(gb(q,r,a)-gb(q,3,a))*su[0])]
        m = 0
        for i,j in enumerate(js[:-1]):
            if j>4: break
            m |= 1<<(j-1)
            k = js[i+1]
            terms.append((m,(gb(q,r-j,k-j)-gb(q,4-j,k-j))*su[i+1]))
        for S in range(1<<(n-1)):
            if (S & (S<<1)) or (S & J): continue
            d = S.bit_count()
            e = (-1)**(n-d-J.bit_count())
            for m,v in terms: C[d][m] += e*v
    N = (q-1)**(r-4)
    return [tuple(c[0]-N*sum(c[i]*full[i] for i in range(1,16) if i & ~T)
                  for c in C) for T in range(16)]

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    while out and out[-1]==0: out.pop()
    return out

# Each flag count has degree <= binom(r,2): full affine prefixes through
# rank j have degree <= sum(4-i, i=1..j), the suffix <= binom(r-j,2),
# and the adjustable-fiber count has degree r-4.
def certificates(r,fn,start=2):
    degree = comb(r,2)+3
    vals = [[fn(q,g) for g in vertices(q,r)] for q in range(start,start+degree+3)]
    result = [newton(list(a)) for a in zip(*vals)]
    assert all(len(v)<=degree+1 for v in result)
    return result

def summarize(cs):
    return (min(min(c) for c in cs), min(c[0] for c in cs),
            sorted({len(c)-1 for c in cs}))
def good(cs):
    return all(c and c[0]>0 and min(c)>=0 for c in cs)
def ev(g,a,b):
    return sum(x*(-a)**i*b**(len(g)-1-i) for i,x in enumerate(g))

for r in (6,7):
    for i in range((r-1)//2+1):
        cs = certificates(r,lambda q,g:g[i])
        print("rank",r,"coefficient",i,"nonnegative Newton certificate:",good(cs),
              "(min coefficient, min at 2, degrees)",summarize(cs))
    if r==6:
        cs = certificates(r,lambda q,g:2*(q-1)*g[1]-5*g[0]-(q-1)**2*g[2])
        print("rank 6 strict 4/5 bound:",good(cs),summarize(cs))
        if not good(cs):
            print("failed statuses",[(i,min(c),c[0]) for i,c in enumerate(cs) if min(c)<0 or c[0]<=0])
    choices = ([(-1,Fraction(2,5)),(-1,Fraction(1,2))] if r==6 else
               [(-1,Fraction(1,3)),(-1,Fraction(2,5)),(-1,Fraction(1,4)),
                (1,Fraction(3,2)),(1,Fraction(5,3)),(1,Fraction(2))])
    for sign,z in choices:
        cs = certificates(r,lambda q,g:sign*ev(g,z.numerator*(q-1),z.denominator))
        print("rank",r,"sign",sign,"at -(q-1)*",z,good(cs),summarize(cs))
        if not good(cs):
            for start in (3,4,5,8,16):
                tail = certificates(r,lambda q,g:sign*ev(g,z.numerator*(q-1),z.denominator),start)
                if good(tail):
                    print("  holds from",start,"onward",summarize(tail))
                    break

# Derive leading terms for full and empty fibers, to choose a realizable
# asymptotic mixture rather than just optimizing continuous weights.
for r in (6,7):
    for T in (0,15):
        L = []
        for i in range((r-1)//2+1):
            c = newton([vertices(q,r)[T][i] for q in range(2,2+comb(r,2)+2)])
            from math import factorial
            L.append((len(c)-1,Fraction(c[-1],factorial(len(c)-1))))
        print("leading terms (degree,coefficient) rank/status",r,T,L)
```
