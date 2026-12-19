```python
from fractions import Fraction as Q
from math import comb, gcd
from collections import Counter
from time import monotonic

# Extend the triple test to unbounded width for fixed middle offset a.
# Prior computation covers w<=318; odd w and even a are impossible.
# In odd n let x=n-2k-2w, D=x+2w, b=w-a. The required second
# ratio exceeds 1 only if x^2+(w-3a)x-2a(2w-a)<0. At x=4a
# this quadratic is 6a^2, so only positive odd x<4a need be tested.

def exp_bound(t, upper):
    term = total = Q(1)
    for j in range(1, 13):
        term = term*t/j
        total += term
    if not upper:
        return total
    assert 0 <= t < 14
    return total + term*t/13/(1-t/14)

def exclude(a, x, L, H):
    # Prove exclusion simultaneously for all real w in [L,H],
    # with H=None representing +infinity.
    yl, yh = (Q(1,H) if H is not None else Q(0)), Q(1,L)
    def interval(c,d):
        v1, v2 = c+d*yl, c+d*yh
        return min(v1,v2), max(v1,v2)
    B = interval(1,-a)
    J = interval(1,x-a)
    U = interval(2,x-a)
    V = interval(1,x)
    W = interval(2,x-2*a)
    E = interval(2,x)
    assert min(B[0],J[0],U[0],V[0],W[0]) > 0
    target_lo = Q(a,x)*U[0]*W[0]/V[1]
    target_hi = Q(a,x)*U[1]*W[1]/V[0]

    # log(first target) = sum_{s=0,x,x/2} -log(1-a/(w+s)).
    # It lies between 3a/(w+x) and 3a/(w-a). For each binomial
    # step log(v/u) lies between (v-u)/v and (v-u)/u.
    # Summing the first a steps gives
    # k+D >= (D-a)(w-a)/3,  k+1 <= (D-a)(w+x)/3.
    # The sum of the step differences on the remaining b steps is b(x+b).
    # In their log sum T, replace denominators by k+D and k+1,
    # respectively. Divide numerator and denominator by w^2.
    tlo = 3*B[0]*J[0]/(U[1]*V[1] + 3*E[1]*yh)
    if exp_bound(tlo, False) > target_hi:
        return True
    den = U[0]*B[0] - 3*E[1]*yh
    if den <= 0:
        return False
    thi = 3*B[1]*J[1]/den
    return thi < 14 and exp_bound(thi, True) < target_lo

def direct(a, x, w, C, near):
    b, D = w-a, 2*w+x
    p2,q2 = a*(x+w+b)*(x+2*b), w*(x+w)*x
    if p2 <= q2:
        return
    p,q = w*(x+w)*D, b*(x+b)*(x+2*b)
    g = gcd(p,q)
    p,q = p//g,q//g
    # The first binomial ratio decreases strictly with k.
    # The same log bounds enclose every possible k, endpoints rounded outward.
    lo = max(0,(D-a)*(w-a)//3-D)
    hi = ((D-a)*(w+x)+2)//3-1
    C["finite width-x tests"] += 1
    C["largest width needing integer search"] = max(C["largest width needing integer search"], w)
    while lo <= hi:
        k = (lo+hi)//2
        diff = q*comb(k+D,a)-p*comb(k+a,a)
        if diff > 0:
            lo = k+1
        elif diff < 0:
            hi = k-1
        else:
            C["integral first ratio"] += 1
            r = q2*comb(k+D-a,b)-p2*comb(k+w,b)
            n = 2*k+D
            if r:
                near.append((n,a,w,x,k,1 if r>0 else -1))
                near.sort(reverse=True)
                del near[6:]
                return
            support = sorted([k,k+a,k+w,n-k,n-k-a,n-k-w])
            S = tuple(sum((-1)**(v-j)*comb(n-3,v-j) for v in support
                          if 0<=v-j<=n-3) for j in range(4))
            assert S == (0,0,0,0)
            C["COUNTEREXAMPLE"] += 1
            print("COUNTEREXAMPLE",n,k,(0,a,w),support,S,flush=True)
            return

def strip(a,C,near):
    for x in range(1,4*a,2):
        L = 320
        while not exclude(a,x,L,None):
            L *= 2
            assert L < 2**40
        C["infinite tails certified"] += 1
        C["largest tail start"] = max(C["largest tail start"],L)
        if L == 320:
            continue
        todo = [(320,L-2)]
        while todo:
            u,v = todo.pop()
            if exclude(a,x,u,v):
                C["finite intervals certified"] += 1
            elif v-u > 126:
                m = 2*((u+v)//4)
                todo.extend([(u,m),(m+2,v)])
            else:
                for w in range(u,v+1,2):
                    direct(a,x,w,C,near)

C,near = Counter(),[]
start = monotonic()
for a in range(1,64,2):
    strip(a,C,near)
    print("ALL WIDTHS complete for middle offsets through",a,
          "increment beyond w=318",dict(C),"largest rejected first-ratio roots",near,
          "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 210:
        break
```
