```python
from math import prod, isqrt
from random import Random

p, M = 17, 289
S = (0,1,2,5,7,15,26,40)
L = prod(S[1:])
E = tuple(-L//i for i in S[1:])
for N in (55,56,57):
    scores = []
    for t in range(N-max(S)):
        vals = [1+24*(j-t) for j in range(N)]
        scores.append(sum(v >= 0 and isqrt(v)**2 == v for v in vals))
    print("benchmark-ratio placement scores, t increasing:", N, scores)

# Compute collisions for W+nP, not nP. W need only be 17-adic:
# it cancels in the logarithm and moves the computation off special divisors.
def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)
def poly(a):
    return trim(x%M for x in a)
def add(a,b):
    return poly((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                for i in range(max(len(a),len(b))))
def scale(a,k):
    return poly(k*x for x in a)
def sub(a,b):
    return add(a,scale(b,-1))
def mul(a,b):
    if not a or not b:
        return ()
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return poly(c)
class Chart(Exception):
    pass
def unit(x):
    if x%p == 0:
        raise Chart
    return pow(x,-1,M)
def divrem(a,b):
    c = unit(b[-1])
    q = [0]*max(0,len(a)-len(b)+1)
    a = list(a)
    while len(a)>=len(b):
        k = len(a)-len(b)
        s = a[-1]*c%M
        q[k] = s
        for j,x in enumerate(b):
            a[k+j] = (a[k+j]-s*x)%M
        while a and not a[-1]:
            a.pop()
    return poly(q),tuple(a)
def rem(a,b):
    return divrem(a,b)[1]
def exact(a,b):
    q,r = divrem(a,b)
    assert not r
    return q
def shift(a,k):
    return (0,)*k+a if a else ()
def inverse(a,u):
    # Multiplication matrix: no spurious failures from a nonunit
    # Euclidean-algorithm leading coefficient in Z/289.
    d = len(u)-1
    cols = [rem(shift(a,j),u) for j in range(d)]
    A = [[c[i] if i<len(c) else 0 for c in cols]+[int(i==0)]
         for i in range(d)]
    for j in range(d):
        h = next((h for h in range(j,d) if A[h][j]%p),None)
        if h is None:
            raise Chart
        A[h],A[j] = A[j],A[h]
        k = unit(A[j][j])
        A[j] = [k*v%M for v in A[j]]
        for h in range(d):
            if h!=j:
                k = A[h][j]
                A[h] = [(x-k*y)%M for x,y in zip(A[h],A[j])]
    return poly(row[-1] for row in A)

F = (1,)
for e in E:
    F = mul(F,poly([-e,1]))
def point(x,y):
    P = (poly([-x,1]),poly([y]))
    assert not rem(sub(F,mul(P[1],P[1])),P[0])
    return P
def plus(P,Q):
    u,v = P
    h,w = Q
    if P==Q:
        c = rem(mul(exact(sub(F,mul(v,v)),u),inverse(scale(v,2),u)),u)
    else:
        c = rem(mul(sub(w,v),inverse(u,h)),h)
    v = add(v,mul(u,c))
    u = mul(u,h)
    while len(u)>4:
        h = exact(sub(F,mul(v,v)),u)
        u = scale(h,unit(h[-1]))
        v = rem(scale(v,-1),u)
    assert not rem(sub(F,mul(v,v)),u)
    return u,v
def key(P):
    return tuple(trim(x%p for x in r) for r in P)
def trace(a,u):
    t = 0
    for j in range(len(u)-1):
        z = rem(shift(a,j),u)
        if j<len(z):
            t += z[j]
    return t%p
def signature(A,B):
    assert key(A)==key(B)
    u,v = A
    h,w = B
    du = poly(((b-a)%M)//p for a,b in zip(u,h))
    deriv = poly(i*u[i] for i in range(1,len(u)))
    z = rem(mul(scale(du,-1),inverse(mul(deriv,v),u)),u)
    return tuple(trace(shift(z,j),u) for j in range(3))

lifts = {}
for x in range(p):
    fx = prod(x-e for e in E)%M
    ys = [y for y in range(M) if y*y%M==fx and y%p]
    if ys:
        lifts[x] = [point(x,y) for y in ys]
for e in E:
    lifts[e%p] = [point(e,0)]
rng = Random(1703)
def auxiliary():
    xs = rng.sample(sorted(lifts),3)
    return plus(plus(rng.choice(lifts[xs[0]]),rng.choice(lifts[xs[1]])),
                rng.choice(lifts[xs[2]]))

def log_row(x,y):
    P = point(x,y)
    jumps = {1:P}
    for n in range(2,17):
        for k in range(1,n//2+1):
            if k in jumps and n-k in jumps:
                try:
                    jumps[n] = plus(jumps[k],jumps[n-k])
                    break
                except Chart:
                    pass
    print("point and available jumps:",(x,y),list(jumps))
    for trial in range(40):
        W = auxiliary()
        values,seen = {0:W},{key(W):0}
        last = 0
        for n in range(1,650):
            if n-last>max(jumps):
                break
            for k,J in jumps.items():
                if n-k not in values:
                    continue
                try:
                    C = plus(values[n-k],J)
                    break
                except Chart:
                    continue
            else:
                continue
            values[n] = C
            last = n
            if len(C[0])!=4:
                continue
            r = key(C)
            if r in seen:
                m = seen[r]
                try:
                    row = signature(values[m],C)
                except Chart:
                    continue
                print("W; m,n; (W+mP),(W+nP) mod 289; log/17 mod 17:",
                      W,m,n,values[m],C,row)
                return row
            seen[r] = n
    print("no smooth collision in translated charts")
    return None

pts = [(0,pow(L,3,M))]
for a,b,h in [(-21,1,31920),(-3,2,4851),(1,24,73698625)]:
    assert h*h == prod(a+i*b for i in S)
    pts.append((L*b*pow(a,-1,M)%M,L**3*h*pow(a,-4,M)%M))
rows = [log_row(x,y) for x,y in pts]
from itertools import combinations
print("log rows:",rows)
for inds in combinations(range(len(rows)),3):
    a,b,c = (rows[i] for i in inds)
    if a is not None and b is not None and c is not None:
        d = sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
                for i in range(3))
        print("indices and log minor mod 17:",inds,d%p)
```
