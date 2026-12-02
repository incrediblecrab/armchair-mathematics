```python
from math import gcd
from functools import cache
from itertools import permutations

def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return tuple(p)

def prim(p):
    p = trim(p)
    if not p:
        return ()
    g = gcd(*p)
    return tuple(x//g for x in p)

def add(f,g):
    return trim([(f[i] if i<len(f) else 0)+(g[i] if i<len(g) else 0)
                 for i in range(max(len(f),len(g)))])

def scale(k,f):
    return tuple(k*v for v in f)

def shift(f):
    return (0,)+f if f else ()

@cache
def pick(f,g):
    # Is g/f a Pick rational function? Inputs have positive leading terms.
    # Subtract its real affine quotient, then take the negative reciprocal.
    # The primitive pseudo-remainder has the same sign as the true remainder.
    while True:
        if len(g)>len(f)+1:
            return False
        rem = g
        while len(rem)>=len(f):
            k = len(rem)-len(f)
            a,b = f[-1],rem[-1]
            d = gcd(a,b)
            rem = prim(add(scale(a//d,rem),(0,)*k+scale(-b//d,f)))
        if not rem:
            return True
        if rem[-1]>=0 or len(rem)!=len(f)-1:
            return False
        f,g = scale(-1,rem),f

@cache
def ordered(f,g):
    # Both g/f and t*f/g Pick: at any upper-half-plane z the angle
    # from f(z) to g(z) lies between 0 and arg(z). Ignore zero summands.
    if not f or not g:
        return True
    f,g = prim(f),prim(g)
    return pick(f,g) and pick(g,shift(f))

def extend(f,g,q):
    N = len(f)
    suffix = [()]*(N+1)
    prefix = [()]*(N+1)
    for i in range(N-1,-1,-1):
        suffix[i] = add(suffix[i+1],f[i])
    for i in range(N):
        prefix[i+1] = add(prefix[i],g[i])
    return ([scale(q**(N-i),add(suffix[i],shift(prefix[i]))) for i in range(N+1)],
            [scale(q**(N-i),suffix[i]) for i in range(N+1)])

comparisons = 0
for q in (2,3,5,11):
    f = g = [(1,)]
    for n in range(2,22):
        f,g = extend(f,g,q)
        ix = range(n) if n<=12 else sorted({0,1,n//3,n//2,n-2,n-1})
        pairs = [(f[i],f[j]) for i in ix for j in ix if i<=j]
        pairs += [(g[i],g[j]) for i in ix for j in ix if i<=j]
        pairs += [(g[i],f[j]) for i in ix for j in ix if i<=j]
        prefs,sufs = [()], [()]*(n+1)
        for i in range(n):
            prefs.append(add(prefs[-1],g[i]))
        for i in range(n-1,-1,-1):
            sufs[i] = add(sufs[i+1],f[i])
        pairs += [(prefs[j+1],sufs[i]) for i in ix for j in ix]
        for i in ix:
            A = B = ()
            for j in range(i,n):
                A,B = add(A,f[j]),add(B,g[j])
                if j in ix:
                    pairs.append((B,A))
        for a,b in pairs:
            assert ordered(a,b),(q,n,a,b)
        comparisons += len(pairs)
    pick.cache_clear()
    ordered.cache_clear()
print("Exact ordered-pair checks for the proposed interlacing induction:",comparisons)

@cache
def gb(q,d,k):
    if k==0: return 1
    return gb(q,d,k-1)*(q**(d-k+1)-1)//(q**k-1)

count = 0
for n in range(3,8):
    for q in (2,3,5):
        by_des = [[0]*n for _ in range(1<<(n-1))]
        for w in permutations(range(1,n+1)):
            inv = sum(u>v for i,u in enumerate(w) for v in w[i+1:])
            des = sum(1<<i for i in range(n-1) if w[i]>w[i+1])
            by_des[des][w[-1]-1] += q**inv
        for bit in range(n-1):
            for J in range(1<<(n-1)):
                if J>>bit&1:
                    by_des[J] = [x+y for x,y in zip(by_des[J],by_des[J^(1<<bit)])]
        for d in (n,n+1,n+2,2*n+4):
            for J,row in enumerate(by_des):
                space,flag = d,1
                for j in range(n-1,0,-1):
                    if J>>(j-1)&1:
                        flag *= gb(q,space,j)
                        space = j
                assert flag==sum(w*gb(q,d-k,n-k) for k,w in enumerate(row,1))
                count += 1
print("Gaussian flag expansion by standardized last value, exact identities checked:",count)
```
