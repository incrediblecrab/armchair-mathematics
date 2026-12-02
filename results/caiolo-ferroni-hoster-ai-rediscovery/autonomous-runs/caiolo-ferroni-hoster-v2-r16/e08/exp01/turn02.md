```python
from fractions import Fraction as Q
from itertools import combinations
from functools import cache

@cache
def flag_terms(r):
    # q(T) = Pr(ascents are contained in T). Möbius-invert to exact ascents.
    coeff = {}
    for S in range(1 << (r-2)):
        if S & (S << 1):
            continue
        j = S.bit_count()
        T = S
        while True:
            if T not in coeff:
                coeff[T] = [0]*((r-1)//2+1)
            coeff[T][j] += (-1)**(j-T.bit_count())
            if not T:
                break
            T = (T-1) & S
    return coeff

def flag_gamma(a):
    # For one maximal flag, random order on the ground set makes the labels
    # order-equivalent to independent exponential clocks of rates a_i.
    r = len(a)
    A = [0]
    for v in a:
        A.append(A[-1]+v)
    g = [Q(0)]*((r-1)//2+1)
    for T,coeff in flag_terms(r).items():
        lo = 0
        den = 1
        for i in range(r):
            if i and T >> (i-1) & 1:
                lo = i
            den *= A[i+1]-A[lo]
        # Omit the common positive numerator prod(a_i).
        for j,k in enumerate(coeff):
            if k:
                g[j] += Q(k,den)
    return tuple(v/g[0] for v in g)

def evalg(g,x):
    s = 0
    for v in reversed(g):
        s = s*x+v
    return s

def negative_roots3(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d > 0

def scan(r):
    sizes = [1,2,3,5,10,30,100,1000,10**6]
    data = {}
    for p in range(r-1):
        for s in sizes:
            for t in sizes:
                a = [1]*r
                a[p],a[-1] = s,t
                data[tuple(a)] = flag_gamma(tuple(a))
    print("rank",r,"flag types",len(data))
    if r == 5:
        key = min(data,key=lambda a: data[a][1]**2/(4*data[a][2]))
        g = data[key]
        print("worst flag ratio",key,g[1]**2/(4*g[2]),g)
    else:
        bad = [a for a,g in data.items() if not negative_roots3(g)]
        print("nonpositive cubic discriminants",len(bad),bad[:2])
    if r==5:
        levels = [Q(1,8),Q(1,4),Q(1,3),Q(1,2),Q(2,3),Q(1),Q(3,2),Q(2),Q(4)]
    elif r==7:
        levels = list(map(Q,["1/32","1/16","1/12","1/10","1/8","1/6","1/4","1/3","1/2","2/3","1","2","3","4","5","8","12","16"]))
    else:
        levels = list(map(Q,["1/64","1/32","1/24","1/16","1/12","1/10","1/8","1/6","1/4","1/3","1/2","2/3","1","2","3","4","8"]))
    for s in levels:
        vals = [evalg(g,-s) for g in data.values()]
        neg = sum(z<0 for z in vals)
        pos = sum(z>0 for z in vals)
        print(str(-s),("all -" if neg==len(vals) else "all +" if pos==len(vals) else (neg,pos)))
    if r==5:
        for i in range(r-1):
            a=tuple(10**6 if j==i else 1 for j in range(r))
            print("single large jump",i+1,tuple(float(v) for v in data[a]))

for r in (5,7,8):
    scan(r)
```
