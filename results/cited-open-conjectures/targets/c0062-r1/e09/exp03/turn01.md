```python
from functools import cache
from itertools import product, accumulate
from math import comb
from sympy import Matrix, symbols, factor

D = 94  # Simultaneously covers t^(2k) for all three k.
Z, I = (), (1,)

def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def add(a, b):
    if len(a) < len(b):
        a, b = b, a
    c = list(a)
    for i, x in enumerate(b):
        c[i] += x
    return trim(c)

def scale(a, v):
    return tuple(x*v for x in a) if v else Z

def mul(a, b):
    if not a or not b:
        return Z
    if len(a) == 1:
        return scale(b, a[0])
    if len(b) == 1:
        return scale(a, b[0])
    c = [0]*min(D, len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:D-i]):
                c[i+j] += x*y
    return trim(c)

@cache
def minus_power(i):
    assert i >= 1
    return (1,) + (0,)*(i-1) + (-1,)

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((v,)+s for v in range(min(n, cap), 0, -1)
                 for s in parts(n-v, v))

@cache
def drops(a, j):
    if not j:
        return (a,)
    out = set()
    for i, v in enumerate(a):
        if i+1 == len(a) or v > a[i+1]:
            b = a[:i]+((v-1,) if v > 1 else ())+a[i+1:]
            out.update(drops(b, j-1))
    return tuple(sorted(out))

def contains(a, b):
    return len(a) >= len(b) and all(x >= y for x, y in zip(a, b))

@cache
def dist(a, b):
    return sum(a)-sum(min(x,y) for x,y in zip(a,b))

@cache
def gauss(n, k):
    if not 0 <= k <= n:
        return Z
    if k == 0 or k == n:
        return I
    return add(gauss(n-1,k), (0,)*(n-k)+gauss(n-1,k-1))

@cache
def strip(a, b, vertical):
    # Outer shape a, inner shape b. Horizontal = one-variable P branching;
    # vertical = coefficient of P_a in e_(|a|-|b|) P_b.
    if not contains(a,b):
        return Z
    bb = b+(0,)*(len(a)-len(b))
    w = I
    if vertical:
        if any(x-y > 1 for x,y in zip(a,bb)):
            return Z
        for i in set(a):
            k = sum(x == i and y < i for x,y in zip(a,bb))
            w = mul(w, gauss(a.count(i), k))
    else:
        if any(y < x for y,x in zip(bb,a[1:])):
            return Z
        for i in set(b):
            if b.count(i) > a.count(i):
                w = mul(w, minus_power(b.count(i)))
    return w

@cache
def chain(a,b,sizes,vertical):
    if not sizes:
        return I if a == b else Z
    if len(sizes) == 1:
        return strip(a,b,vertical)
    ans = Z
    for g in drops(a,sizes[0]):
        if contains(g,b):
            w = strip(a,g,vertical)
            if w:
                ans = add(ans, mul(w,chain(g,b,sizes[1:],vertical)))
    return ans

@cache
def matrices(rows,cols):
    if not rows:
        return int(not any(cols))
    return sum(matrices(rows[1:],tuple(x-y for x,y in zip(cols,v)))
               for v in product(*(range(x+1) for x in cols))
               if sum(v) == rows[0])

# m_tau = sum_eta inverse[tau,eta] h_eta; h_eta[-X]=(-1)^j e_eta.
basis = {}
inverse = {}
for j in range(1,5):
    u = basis[j] = parts(j,j)
    H = Matrix([[matrices(eta,tau) for tau in u] for eta in u])
    F = H.inv()
    assert all(x.is_Integer for x in F)
    inverse[j] = [(i,l,int(F[i,l])*(-1)**j) for i in range(len(u))
                  for l in range(len(u)) if F[i,l]]

@cache
def gram(a,b,j):
    # [q^j P_b] P_a[X-qX], i.e. the Gram entry divided by ||P_b||_t^2.
    if dist(a,b) > j:
        return Z
    ans = Z
    for g in drops(a,j):
        if not contains(b,g):
            continue
        h = [chain(a,g,s,False) for s in basis[j]]
        v = [chain(b,g,s,True) for s in basis[j]]
        for i,l,c in inverse[j]:
            if h[i] and v[l]:
                ans = add(ans, scale(mul(h[i],v[l]),c))
    return ans

def compute(p):
    L = (6,)*3+(4,)*p+(2,)*p
    M = (5,)*3+(4,)*p+(2,)*p+(1,)*3
    n = sum(L)
    pref = tuple(accumulate(L))
    pool = [a for a in parts(n,L[0])
            if dist(L,a)+dist(a,M) <= 4 and
            all(x >= y for x,y in zip(pref,accumulate(a)))]
    assert L in pool and M in pool and dist(L,M) == 3

    @cache
    def monic(b,h):
        if not h:
            return I if b == L else Z
        if b == L or dist(L,b) > h:
            return Z
        ans = Z
        for j in range(1,h+1):
            for a in pool:
                if dist(L,a) <= h-j and dist(a,b) <= j:
                    x = monic(a,h-j)
                    if x:
                        ans = add(ans,mul(x,gram(a,b,j)))
        return scale(ans,-1)

    U = [monic(M,h) for h in range(5)]
    assert U[:3] == [Z]*3
    hook = [I,Z,Z,Z,Z]
    for i,row in enumerate(L):
        for col in range(1,row+1):
            a = row-col
            l = 1+sum(x >= col for x in L[i+1:])
            if not a:
                hook = [mul(x,minus_power(l)) for x in hook]
            elif a <= 4:
                for h in range(4,a-1,-1):
                    hook[h] = add(hook[h],scale(mul(hook[h-a],(0,)*l+I),-1))
    B = []
    for h in (3,4):
        b = Z
        for j in range(h+1):
            b = add(b,mul(U[j],hook[h-j]))
        B.append(b)
    t = symbols("t")
    print("p =",p,"size =",n,"retained shapes =",len(pool),flush=True)
    for h,b in zip((3,4),B):
        print("B"+str(h),"mod t^94, factored representative:",
              factor(sum(x*t**i for i,x in enumerate(b))),flush=True)
    norm = tuple(comb(n-1+i,n-1) for i in range(D))
    C3,C4 = [(mul(b,norm)+(0,)*D)[:D] for b in B]
    for k in (11,23,47):
        first = C3[:k]
        second = [C3[k+r]+C4[r] for r in range(k)]
        for band,v in ((3,first),(4,second)):
            loc = v.index(min(v))
            positive = next(((band*k+i,x) for i,x in enumerate(v) if x>0),None)
            print("k,band,min,first minimizing d,first positive(d,value),#zero,#negative:",
                  k,band,min(v),band*k+loc,positive,v.count(0),sum(x<0 for x in v))
        loc = second.index(min(second))
        print("collision-min summands:",C3[k+loc],C4[loc],
              "negative C4 summands in band:",sum(x<0 for x in C4[:k]),flush=True)
    monic.cache_clear()

assert gram((2,),(1,1),1) == (-1,0,1)
for p in (1,2,3):
    compute(p)
```
