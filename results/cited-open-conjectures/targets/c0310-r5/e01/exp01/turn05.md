```python
from math import comb, prod
from time import monotonic
import sys
sys.set_int_max_str_digits(0)

def det(A):
    A = [row[:] for row in A]
    sign, den = 1, 1
    for j in range(len(A)-1):
        if not A[j][j]:
            i = next((i for i in range(j+1,len(A)) if A[i][j]), None)
            if i is None:
                return 0
            A[i], A[j] = A[j], A[i]
            sign = -sign
        for i in range(j+1,len(A)):
            for k in range(j+1,len(A)):
                A[i][k], rem = divmod(A[i][k]*A[j][j]-A[i][j]*A[j][k],den)
                assert not rem
        den = A[j][j]
    return sign*A[-1][-1]

def interpolate(f):
    a, fac = [], 1
    while f:
        c, rem = divmod(f[0],fac)
        assert not rem
        a.append(c)
        f = [y-x for x,y in zip(f,f[1:])]
        fac *= len(a)
    p = [a[-1]]
    for j in reversed(range(len(a)-1)):
        p = [a[j]-j*p[0]] + [x-j*y for x,y in zip(p,p[1:])] + p[-1:]
    return p

def floorlog_ratio(x,y):
    assert x > 0 and y > 0
    e = x.bit_length()-y.bit_length()
    return e - int(x < (y<<e) if e >= 0 else (x<<-e) < y)

def audit(r,s,f):
    D = r*s + 3*r*(r-1)
    d = D//2
    assert D == 2*d and len(f) == d+1
    g = interpolate(f)
    # At (a,b)=(1,-1), group the even and odd indices of the checkerboard matrix.
    def at_minus_one(n):
        return 0 if n%2 else (-1)**(n//2)*prod(range(1,n,2))**2
    B = [[at_minus_one(s+3+6*(i+j)) for j in range(r//2)] for i in range(r//2)]
    assert g[-1] == (-1)**(d+r//2)*det(B)**2 < 0

    p = [0]*(d+1)
    negative_mass = 0
    for j,c in enumerate(g):
        n = 2*(d-j)
        b = 1
        for i in range(d-j+1):
            p[j+i] += c*b
            if i != d-j:
                b = b*(n-i)//(i+1)
        if c < 0:
            negative_mass -= c*b

    for k,c in enumerate(p):
        if c < 0:
            print("NEGATIVE (u,v,r,s,k), D, ordinary coefficient:",
                  (3,3,r,s,k),D,c,flush=True)
            raise SystemExit
    assert 2*sum(p)-p[-1] == det([[(s+3*(i+j)+1)**(s+3*(i+j))
                                    for j in range(r)] for i in range(r)])
    print("r,s,D; ordinary half-coefficients, zeros, drops; negative gamma terms;"
          " floor(log2(center / all negative central mass)), floor(log2(center / abs(top gamma))):",
          r,s,D,len(p),p.count(0),sum(x>y for x,y in zip(p,p[1:])),
          sum(c<0 for c in g),floorlog_ratio(p[-1],negative_mass),
          floorlog_ratio(p[-1],-g[-1]),flush=True)
    if r == 2 and s == 1:
        print("I=(0,3), J=(1,4): ordinary half, negative central mass:",p,negative_mass,flush=True)

ranks = (2,6,10,14,18,22,26)
shifts = (1,7)
R = max(ranks)
indices = list(range(1,max(shifts)+6*(R-1)+1,3))
pairs = [[(h*(n+1-h),(n+1-2*h)**2) for h in range(1,n//2+1)] for n in indices]
halfdegrees = {(r,s):(r*s+3*r*(r-1))//2 for r in ranks for s in shifts}
samples = {key:[] for key in halfdegrees}
start = monotonic()
for z in range(max(halfdegrees.values())+1):
    m = [((n+1)//2 if n%2 else 1)*prod(a+b*z for a,b in row)
         for n,row in zip(indices,pairs)]
    prev,cur = [1]*len(m),m
    for r in range(2,R+1):
        nxt = []
        for i in range(len(cur)-2):
            den = prev[i+2]
            if den:
                q,rem = divmod(cur[i]*cur[i+2]-cur[i+1]**2,den)
                assert not rem
            else:
                q = det([[m[i+a+b] for b in range(r)] for a in range(r)])
            nxt.append(q)
        prev,cur = cur,nxt
        if r in ranks:
            for s in shifts:
                key = r,s
                if key in samples:
                    samples[key].append(cur[(s-1)//3])
                    if z == halfdegrees[key]:
                        audit(r,s,samples.pop(key))
    if monotonic()-start > 255:
        break
print("uncompleted targets:",sorted(samples),flush=True)
```
