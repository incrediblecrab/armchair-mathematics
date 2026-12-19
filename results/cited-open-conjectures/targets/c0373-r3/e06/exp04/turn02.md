```python
from math import factorial, comb, prod
from decimal import Decimal, getcontext, MAX_PREC, MAX_EMAX
import sys

E, R = 34, 6
S = factorial(E)
sys.set_int_max_str_digits(0)
getcontext().prec = MAX_PREC
getcontext().Emax = MAX_EMAX

try:
    from flint import fmpz_poly
except ImportError:
    fmpz_poly = None

def linear(p, a, b):
    return ([a*p[0]] +
            [a*p[i] + b*p[i-1] for i in range(1,len(p))] +
            [b*p[-1]])

def base(e):
    # e! times the shoulder polynomial is
    # sum_t (-1)^(e-t) binom(e,t) (n)_t^2 (2n-2t-1)_(e-t),
    # with falling factorials. Substitute n=2e+x.
    ans = [0]*(2*e+1)
    square = [1]
    for t in range(e+1):
        p = square
        for j in range(e-t):
            p = linear(p, 4*e-2*t-1-j, 2)
        c = (-1)**(e-t)*comb(e,t)
        for i,v in enumerate(p):
            ans[i] += c*v
        square = linear(linear(square,2*e-t,1),2*e-t,1)
    assert ans[-1] == 1 and min(ans) > 0
    return [v*(S//factorial(e)) for v in ans]

def partitions(n,cap):
    if not n:
        yield ()
    for j in range(min(n,cap),0,-1):
        for mu in partitions(n-j,j):
            yield (j,)+mu

def hook_value(n,e):
    ans = 0
    for mu in partitions(e,e):
        m = len(mu)
        H = prod(mu[i]-j+sum(v>=j for v in mu[i:])
                 for i in range(m) for j in range(1,mu[i]+1))
        roots = list(range(e-m))+[e+v-j for j,v in enumerate(mu,1)]
        dim, rem = divmod(prod(n-z for z in roots),H)
        assert not rem
        ans += dim*dim
    return ans

def shift(p,h):
    q = p.copy()
    for i in range(len(q)-2,-1,-1):
        for j in range(i,len(q)-1):
            q[j] += h*q[j+1]
    return q

def mul(a,b):
    if fmpz_poly is not None:
        p = fmpz_poly(a)
        return [int(x) for x in (p*(p if a is b else fmpz_poly(b))).coeffs()]
    assert min(a)>=0 and min(b)>=0
    if min(len(a),len(b)) <= 12:
        q = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                q[i+j] += x*y
        return q
    # Exact carry-free decimal convolution, using libmpdec's fast product.
    bits = max(a).bit_length()+max(b).bit_length()+min(len(a),len(b)).bit_length()
    w = 1+bits*30103//100000
    def pack(v):
        return Decimal(''.join(str(c).zfill(w) for c in reversed(v)))
    x = pack(a)
    y = x if a is b else pack(b)
    s = str(x*y).zfill(w*(len(a)+len(b)-1))
    return [int(s[i:i+w]) for i in range(len(s)-w,-1,-w)]

row = [base(e) for e in range(E+1)]
for e,p in enumerate(row):
    # Independent RSK/hook checks, including polynomial identity for e<=8.
    for h in (range(2*e+1) if e<=8 else (0,)):
        assert sum(v*h**i for i,v in enumerate(p)) == S*hook_value(2*e+h,e)
print("base cross-checks passed", flush=True)

first_stop = {0:0}
for r in range(1,R+1):
    nxt, passed, misses = [], [], []
    total = 0
    for d in range(len(row)-1):
        # The previous polynomial for e is centered at n=2(e+r-1).
        # Align all three at n=2(d+r) before multiplying.
        mid = shift(row[d],2)
        A = mul(mid,mid)
        B = mul(shift(row[d-1],4),row[d+1]) if d else [0]
        q = [a-b for a,b in zip(A,B,strict=True)]
        assert len(q) == 2**(r+1)*d+1
        if min(q)<=0:
            misses.append((d,q[0]<0,sum(v<0 for v in q)))
        # A/B >= 21/8 > (3+sqrt(5))/2 is a local stopping
        # certificate at depth r-1, not a required positivity condition.
        if all(8*a>=21*b for a,b in zip(A,B)):
            passed.append(d)
            first_stop.setdefault(d,r-1)
        nxt.append(q)
        total += len(q)
        if r==R and d%5==0:
            print("depth",r,"through d",d,"misses",misses,
                  "stop-certified this pass",passed,flush=True)
    print("depth",r,"defects 0..",len(nxt)-1,"coefficients",total,
          "positivity misses",misses,"21/8 certified at depth",r-1,passed,
          flush=True)
    if misses:
        break
    row = nxt
print("first certified local depths:",sorted(first_stop.items()),flush=True)
```
