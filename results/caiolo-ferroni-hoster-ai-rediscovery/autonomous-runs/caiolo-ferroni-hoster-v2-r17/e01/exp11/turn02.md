```python
from functools import cache
from math import comb, factorial
from time import monotonic
import sympy as sp

start = monotonic()

def positive_sturm(g, bits):
    # Enclose the exact monic Sturm remainders in dyadic intervals.
    # Return success only if every negative remainder has positive
    # leading and constant coefficients and the degrees drop by one.
    U = 1 << bits
    def monic(f):
        return [(U, U)] + [((z << bits)//f[0], (z << bits)//f[0]+1)
                            for z in f[1:]]
    n = len(g)-1
    f = g[::-1]
    a = monic(f)
    b = monic([f[j]*(n-j) for j in range(n)])
    while len(b) > 1:
        L = a[1][0] - b[1][1]
        R = a[1][1] - b[1][0]
        if L < 0:
            return False
        # For monic a,b the quotient is t + a[1] - b[1].
        rem = []
        for j in range(2, len(a)):
            lo, hi = b[j] if j < len(b) else (0, 0)
            lo += ((L*b[j-1][0]) >> bits) - a[j][1]
            hi += ((R*b[j-1][1]) >> bits) + 1 - a[j][0]
            if lo <= 0:
                return False
            rem.append((lo, hi))
        il = (U*U)//rem[0][1]
        iu = (U*U)//rem[0][0] + 1
        a, b = b, [(U, U)] + [((z*il) >> bits, ((w*iu) >> bits)+1)
                                 for z,w in rem[1:]]
    return True

def exact_profile(g):
    n = len(g)-1
    for mult in (1, 2, 4):
        if positive_sturm(g, mult*(max(g).bit_length()+64)):
            return n, n, 0
    t = sp.Symbol("t")
    f = sp.Poly.from_list(g[::-1], t, domain=sp.QQ).sqf_part()
    chain = f.sturm()
    def variations(vals):
        signs = [z > 0 for z in vals if z]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    return (f.degree(),
            variations(h.LC()*(-1)**h.degree() for h in chain),
            variations(h.TC() for h in chain))

assert exact_profile([31,357,175]) == (2,2,0)
assert exact_profile([2,2,1]) == (2,1,1)
assert exact_profile([1,2,1]) == (1,1,0)

@cache
def onto(m,h,l):
    if l == 0:
        return h**m
    if m < l:
        return 0
    return (h+l)*onto(m-1,h,l) + l*onto(m-1,h,l-1)

@cache
def stir(n,k):
    if k == 0 or k > n:
        return int(n == k)
    return stir(n-1,k-1) + k*stir(n-1,k)

@cache
def blocks(a,b,c):
    out = [0]*(min(a,b)+c+1)
    for h in range(c+1):
        s = stir(c,h)
        if s:
            for l in range(min(a,b)+1):
                out[h+l] += s*(onto(a,h,l)//factorial(l))*onto(b,h,l)
    return tuple((k,z) for k,z in enumerate(out) if z)

@cache
def canon(a,b,c):
    if a == 1:
        a,c = 0,c+1
    if b == 1:
        b,c = 0,c+1
    return min(a,b),max(a,b),c

@cache
def C(n,k):
    return comb(n,k)

def sweep(name, targets, deadline):
    targets = sorted(targets, key=lambda z: (sum(z),z[0]))
    W = (factorial(max(map(sum,targets)))**2).bit_length()+1
    B = 1 << W
    @cache
    def H(a,b,c):
        n = a+b+c
        if n == 1:
            return 1
        r = n-1
        sums = [0]*n
        for i in range(a+1):
            for j in range(b+1):
                u,v = a-i,b-j
                mul = C(a,i)*C(b,j)
                for k,z in blocks(min(u,v),max(u,v),c):
                    d = n-i-j-k
                    if d:
                        sums[d] += (mul*z)*H(*canon(i,j,k))
        assert sums[r] == 1
        num = ((1 if r%2 == 0 else -1)*(B-1)) << (W*r)
        for d in range(1,r+1):
            z = sums[d]
            v = (z << (W*(d+1))) - z
            num += v if d%2 else -v
        h, rem = divmod(num,B-1)
        assert not rem and h > 0
        return h
    ranges = {}
    count = 0
    last = None
    profiles = {}
    for p,q in targets:
        D = p+q-2
        v = H(*canon(p,q,0))
        h = [(v >> (W*j)) & (B-1) for j in range(D+1)]
        assert v >> (W*(D+1)) == 0 and h == h[::-1]
        assert h[0] == sum((-1)**(p+i)*stir(p,i)*factorial(i-1)*i**q
                           for i in range(1,p+1))
        g = []
        for j in range(D//2+1):
            g.append(h[j] - sum(z*C(D-2*i,j-i) for i,z in enumerate(g)))
        assert min(g) > 0
        m,L,R = exact_profile(g)
        key = (len(g)-1-m, m-(L-R), R)
        profiles[key] = profiles.get(key,0)+1
        ranges.setdefault(p,[]).append(q)
        count += 1
        last = (p,q,m,L,R,g[0],g[-1])
        if L-R < m:
            print("FAILURE",name,(p,q),"Gamma ascending",g,
                  "sqfree degree,V(-inf),V(0)",(m,L,R),flush=True)
            return True
        if (p == q and p%5 == 0) or (p == 3 and q%32 == 0):
            print("milestone",last,flush=True)
        if monotonic() >= deadline:
            break
    print(name,"tested",count,"q ranges",
          [(p,min(qs),max(qs)) for p,qs in sorted(ranges.items())],
          "profiles (degree loss,deficit,V(0))",profiles,
          "last (p,q,m,L,R,g0,gm)",last,
          "total elapsed",round(monotonic()-start,1),flush=True)
    H.cache_clear()
    return False

# Both batches are disjoint from the previous 406 and from each other.
def previous(p,q):
    return p+q <= 38 or (p <= 8 and q <= 52)

balanced = [(p,q) for p in range(3,32) for q in range(p,63-p)
            if not previous(p,q)]
if not sweep("balanced extension", balanced, start+123):
    strips = [(p,q) for p in range(3,7) for q in range(53,145)
              if p+q > 62]
    sweep("unbalanced extension", strips, start+273)
```
