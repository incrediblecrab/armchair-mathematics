```python
from itertools import accumulate
from math import comb, factorial
from fractions import Fraction
from operator import sub
from time import monotonic

BOUND = 400
start = monotonic()

def size(h, n):
    return 4*n + 3 if h == 0 else (2*n + 1)*h + 2

def suffix(v):
    return list(accumulate(reversed(v)))[::-1]

def minors(u, v):
    a = b = total = 0
    for x, y in zip(u, v):
        total += a*y - b*x
        a += x
        b += y
    return total

def transfer(h, m):
    out = [[] for _ in range(m+1)]
    for t in range(size(h, m)+2):
        if h == 0:
            u, v = [1]*(t+1), list(range(t+1))
        else:
            u, v = [comb(t+h-1-p, h) for p in range(t+1)], [1]*(t+1)
        for n in range(1, m+1):
            if h == 0:
                u, v = suffix(accumulate(u)) if False else suffix(list(accumulate(u))), suffix(list(accumulate(v)))
            else:
                for _ in range(h-1):
                    u, v = suffix(u), suffix(v)
                u, v = list(accumulate(u)), list(accumulate(v))
            if t <= size(h, n)+1:
                out[n].append(minors(u, v))
    return out

def compressed(h, m):
    # x=t-p, D_j(x)=binom(x+j(h-1),jh). T D_j = D_{j+1}(t+1) D_0 - D_{j+1}.
    # The initial columns are D_1,D_0, so their final minor sum is M(T^n D_0,T^(n+1) D_0).
    end = size(h, m)+1
    D = []
    for j in range(m+2):
        v = [0]*j + [1]
        for x in range(j+1, end+2):
            v.append(v[-1]*(x+j*(h-1))//(x-j))
        D.append(v)
    out = [[] for _ in range(m+1)]
    M = [[0]*(m+2) for _ in D]
    sums = [0]*len(D)
    for t in range(end+1):
        col = [v[t] for v in D]
        for j, v in enumerate(col):
            for k in range(j+1, len(D)):
                M[j][k] += v*sums[k] - col[k]*sums[j]
        sums = [s+v for s,v in zip(sums,col)]
        a = [1]
        weights = [(-1)**(j-1)*D[j][t+1] for j in range(1,m+2)]
        for r in range(1,m+2):
            a.append(sum(x*y for x,y in zip(weights,reversed(a))))
        for n in range(1,m+1):
            if t > size(h,n)+1:
                continue
            u = [(-1)**j*a[n-j] for j in range(n+1)] + [0]
            v = [(-1)**j*a[n+1-j] for j in range(n+2)]
            out[n].append(sum((u[j]*v[k]-u[k]*v[j])*M[j][k]
                              for k in range(1,n+2) for j in range(k)))
    return out

def interpolate(f):
    N = len(f)-2
    d = []
    while len(f)>1:
        d.append(f[0])
        f = list(map(sub, f[1:], f))
    assert f == [0] and d[-1] > 0
    c = [d[-1]]
    scale = 1
    for k in range(N-1,-1,-1):
        scale *= k+1
        c = [d[k]*scale-k*c[0]] + [x-k*y for x,y in zip(c,c[1:])] + [c[-1]]
    assert c[0] == 0 and sum(c) == scale == factorial(N)
    return c,scale

for h in (2,3,7,13):
    assert compressed(h,3) == transfer(h,3), h
print("Independent transfer recurrences agree at every interpolation node for h=2,3,7,13 and n=1,2,3.", flush=True)

shapes = terms = neg = zero = central = 0
first = []
bad_trends = []
linear = {}
for h in [0] + list(range(2,(BOUND-2)//3+1)):
    m = (BOUND-3)//4 if not h else ((BOUND-2)//h-1)//2
    vals = transfer(h,m) if h < 12 else compressed(h,m)
    for n in range(1,m+1):
        c,den = interpolate(vals[n])
        N = size(h,n)
        linear[h,n] = Fraction(c[1],den)
        shapes += 1
        terms += N
        zero += c[1:].count(0)
        if min(c)<0:
            degrees = [k for k,x in enumerate(c) if x<0]
            neg += len(degrees)
            if len(first)<5:
                first.append((h,n,N,degrees,Fraction(c[degrees[0]],den)))
                print("NEGATIVE",first[-1],flush=True)
        if h == 2:
            assert linear[h,n] == Fraction(1,(2*n+3)*comb(2*n+2,n+1)), n
            central += 1
        for other in ((h,n-1), (h-1,n) if h>=3 else (-1,n)):
            if other in linear and linear[h,n] >= linear[other]:
                bad_trends.append(((h,n),other))
    if h in (0,2,5,11,30,70,132) or monotonic()-start > 235:
        print("through h; shapes, terms, negatives, zeros; seconds:",
              h,shapes,terms,neg,zero,round(monotonic()-start,1),flush=True)
    if monotonic()-start > 235:
        break
print("bound,last h,shapes,terms,negative terms,zero terms:",BOUND,h,shapes,terms,neg,zero)
print("central-binomial linear identity verified through n =",central)
print("nondecreasing linear comparisons along n or along h>=2:",len(bad_trends),bad_trends[:5])
print("sample linear coefficients at n=1:",[(h,str(linear[h,1])) for h in (2,3,4,5,6,8,12) if (h,1) in linear])
```
