```python
from functools import cache
from itertools import accumulate
from math import comb, factorial, gcd
from collections import Counter

@cache
def S(n, k):
    if k == 0:
        return int(n == 0)
    if k > n:
        return 0
    return S(n-1, k-1) + k*S(n-1, k)

@cache
def onto(n, l, h):
    # Assign n labels to l+h boxes, with the last h required to be occupied.
    return sum((-1)**s * comb(h, s) * (l+h-s)**n for s in range(h+1))

@cache
def blocks(p, q, c):
    # l blocks contain universal vertices; h others must contain both colors.
    counts = Counter()
    for l in range(1, c+1):
        for h in range(min(p, q)+1):
            v, rem = divmod(onto(p,l,h)*onto(q,l,h), factorial(h))
            assert rem == 0
            counts[l+h] += S(c,l)*v
    return tuple((k,v) for k,v in counts.items() if v)

@cache
def H(a, b, c):
    n = a+b+c
    if n == 1:
        return (1,)
    r = n-1
    # (F*)^{-1} H* = (zeta^rev)^sgn by Props. 4.6-4.7.
    # Work with (1-x)H so multiplication by [d+1]_x takes two shifts.
    diff = [0]*(r+2)
    diff[r], diff[r+1] = (-1)**r, -(-1)**r
    for i in range(a+1):
        for j in range(b+1):
            choose = comb(a,i)*comb(b,j)
            for k, count in blocks(a-i,b-j,c):
                d = n-i-j-k
                if d == 0:
                    assert (i,j,k,count) == (a,b,c,1)
                    continue
                weight = choose*count*(1 if d%2 else -1)
                for t,z in enumerate(H(i,j,k)):
                    v = weight*z
                    diff[t] += v
                    diff[t+d+1] -= v
    out = list(accumulate(diff))
    assert out[r:] == [0,0]
    out = tuple(out[:r])
    assert out == out[::-1] and min(out) > 0
    # Independent constant-term check: signed linear coefficient of the
    # graphic chromatic polynomial (t)_c sum_u S(a,u)(t-c)_u(t-c-u)^b.
    mu = sum((-1)**(a+u)*S(a,u)*factorial(c+u-1)*(c+u)**b
             for u in range(a+1))
    assert out[0] == mu
    return out

def gamma(Hx):
    d = len(Hx)-1
    g = []
    for j in range(d//2+1):
        g.append(Hx[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    assert min(g) >= 0
    while g[-1] == 0:
        g.pop()
    return g

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    content = gcd(*p)
    return [v//content for v in p]

def sturm(p):
    a = primitive(list(p))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        e = a[:]
        lc = abs(b[-1])
        sign = 1 if b[-1] > 0 else -1
        while len(e) >= len(b):
            shift = len(e)-len(b)
            coef = sign*e[-1]
            e = [lc*v for v in e]
            for i,v in enumerate(b):
                e[i+shift] -= coef*v
            e = primitive(e)
        a,b = b,[-v for v in e]
    def variations(xs):
        signs = [z > 0 for z in xs if z]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return (variations([s[-1]*(-1)**(len(s)-1) for s in seq]),
            variations([s[0] for s in seq]), variations([s[-1] for s in seq]))

def grid_cert(g):
    # A full set of sign changes at strictly negative dyadic rationals is
    # already an exact certificate of simple negative roots. Otherwise use Sturm.
    m = len(g)-1
    if not m or min(g) <= 0:
        return False
    ratios = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    changes, last = 0, 1  # at zero
    for e in range(min(ratios)-2, max(ratios)+3):
        for s in range(8,16):
            p, shift = -(s << max(e-3,0)), max(3-e,0)
            v, power = g[-1], 0
            for z in reversed(g[:-1]):
                power += shift
                v = p*v + (z << power)
            if v:
                cur = 1 if v > 0 else -1
                changes += cur != last
                last = cur
                if changes == m:
                    return True
    return False

def squarefree(p):
    import sympy as sp
    x = sp.Symbol('x')
    f = sp.Poly.from_list(list(reversed(p)),x,domain=sp.ZZ).sqf_part()
    return [int(z) for z in reversed(f.all_coeffs())]

assert H(0,0,7) == (720,15098,56118,56118,15098,720)
results = Counter()
largest = (0,None)
for a, bound in [(2,72),(3,56),(4,44),(5,36),(6,32),(7,28),(8,24)]:
    for c in range(1,6):
        end = bound if c <= 2 else min(bound,36)
        for b in range(a,end+1):
            h = H(a,b,c)
            g = gamma(h)
            if len(g) > 11 and grid_cert(g):
                results['simple via dyadic signs'] += 1
            else:
                vm,v0,vp = sturm(g)
                if vm-v0 == len(g)-1:
                    results['simple via Sturm'] += 1
                else:
                    sf = squarefree(h)
                    vm,v0,vp = sturm(sf)
                    if vm-v0 != len(sf)-1:
                        print("COUNTEREXAMPLE (a,b,c)",(a,b,c),
                              "H ascending",h,"squarefree ascending",sf,
                              "Sturm variations at -inf,0,+inf",(vm,v0,vp),flush=True)
                        raise SystemExit
                    results['real with multiplicities'] += 1
            largest = max(largest,(len(h)-1,(a,b,c)))
            if (a,b,c) in [(2,2,1),(2,8,1),(4,4,2)]:
                print("sample",(a,b,c),"H ascending",h,"gamma",g,
                      "gamma Sturm variations (-inf,0,+inf)",sturm(g),flush=True)
        print("finished (a,c,b-range)",(a,c,a,end),flush=True)
print("total",sum(results.values()),dict(results),"largest degree and triple",largest)
```
