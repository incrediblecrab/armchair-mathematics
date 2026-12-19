```python
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, prod
from bisect import bisect_left, bisect_right
from sympy import factorint, integer_nthroot, isprime

@lru_cache(None)
def certified_prime(p):
    if p < 2**64:
        return bool(isprime(p))
    if not isprime(p):
        return False
    # Pocklington certificate; no probable-prime decision is accepted.
    known = 1
    for l,e in factorint(p-1,limit=20000).items():
        l = int(l)
        if certified_prime(l) and any(
            pow(a,p-1,p) == 1 and gcd(pow(a,(p-1)//l,p)-1,p) == 1
            for a in range(2,70)
        ):
            known *= l**int(e)
            if known*known > p:
                return True
    return False

def factors(q,r):
    parts = [q]
    for j,x in enumerate(r):
        for y in r[:j]:
            for z in (x+y,x-y):
                pieces = []
                for n in parts:
                    g = gcd(z,n)
                    pieces.extend((g,n//g) if 1 < g < n else (n,))
                parts = pieces
    out = {}
    for n in set(parts):
        for p,e in factorint(n,limit=30000).items():
            p = int(p)
            if not certified_prime(p):
                return None
            out[p] = out.get(p,0)+int(e)*parts.count(n)
    assert prod(p**e for p,e in out.items()) == q
    return out

def points(I,d,ms):
    e = [d//i for i in I]
    A,B = sum(e),sum(x*y for j,x in enumerate(e) for y in e[:j])
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        x,y = P
        z,w = Q
        if x == z and y == -w: return None
        s = (3*x*x+2*A*x+B)/(2*y) if x == z else (w-y)/(z-x)
        t = s*s-A-x-z
        return t,s*(x-t)-y
    for m in ms:
        if I == (1,2,15):
            S,R = (F(720),F(19950)),(F(34),F(-336 if m>0 else 336))
        else:
            S,R = None,(F(0),F(isqrt(prod(e))))
        for _ in range(abs(m)): S = add(S,R)
        if S is None: continue
        x,y = S
        assert y*y == prod(x+t for t in e)
        f = x/d
        if abs(f.numerator) > 1:
            yield m,f.numerator,f.denominator

def scan(q,v,fac):
    r = isqrt(v)
    assert gcd(r,q) == 1
    lists = []
    for p,e in fac.items():
        n = p**e
        loc = {r%n,(-r)%n}
        if p == 2 and e >= 3:
            loc |= {(z+n//2)%n for z in loc}
        lift = (q//n)*pow(q//n,-1,n)
        lists.append([z*lift%q for z in loc])
    h = prod(map(len,lists))
    b = 3*h-(2 if h%2 else 1)
    B = (b*b-1)//24
    if 2*q < 3*h*h: return ("tail bound inconclusive",h)
    # Among five roots at least four pairs agree modulo each odd p^e
    # dividing q, and similarly modulo 2^(e-1) at 2. Thus (q/gcd(q,2))^4
    # divides their ten-difference product; their width W has W^5 >= (q/gcd(q,2))^2.
    w,exact = integer_nthroot((q//gcd(q,2))**2,5)
    w = int(w)+(not exact)
    # If five roots have square span <= q*B, their last root is <= U.
    U = q*B//w
    if U >= q: return ("prefix exceeds one period",h)
    sizes = [1,1]
    groups = [[],[]]
    for loc in sorted(lists,key=len,reverse=True):
        j = int(sizes[0] > sizes[1])
        sizes[j] *= len(loc)
        groups[j].append(loc)
    if max(sizes)>1000000: return ("CRT half cap",h,sizes)
    def half(group):
        s = [0]
        for loc in group:
            s = [(x+y)%q for x in s for y in loc]
        return s
    a = half(groups[0])
    c = sorted(half(groups[1]))
    cc = [z-q for z in c]+c
    roots = []
    for x in a:
        i = bisect_left(cc,-x)
        j = bisect_right(cc,U-x,i)
        if len(roots)+j-i>1000000: return ("prefix root cap",h)
        roots.extend(x+y for y in cc[i:j])
    roots.sort()
    assert all(0<=x<=U and (x*x-v)%q==0 for x in roots)
    sq = [x*x for x in roots]
    largest,left = 0,0
    for j,y in enumerate(sq):
        while y-sq[left] > q*B: left += 1
        largest = max(largest,j-left+1)
    # k>h is clear since t=floor((k-1)/h)>=1 gives square span/q >= t^2*q.
    # For 5<=k<=h a winning block must have square span < q*B.
    for k in range(5,largest+1):
        bk = 3*k-(2 if k%2 else 1)
        limit = q*((bk*bk-1)//24)
        for j in range(len(sq)-k+1):
            delta = sq[j+k-1]-sq[j]
            if delta < limit:
                N = max(6,delta//q+1)
                top = isqrt(1+24*(N-1))
                benchmark = (top+5)//6+(top+1)//6
                assert delta%q==0 and benchmark<k
                return ("COUNTEREXAMPLE",N,q,sq[j],roots[j:j+k],benchmark)
    return ("all N clear",h,len(roots),largest)

jobs = [((2,3,6),36),((1,2,4),8),((1,3,7),21),((1,2,5),10),((1,2,15),30)]
for I,d in jobs:
    ms = (-7,7,-8,8,-9,9) if I==(1,2,15) else (15,17,19)
    for m,u,v in points(I,d,ms):
        terms = [v+i*u for i in (0,)+I]
        r = [isqrt(z) for z in terms]
        assert [x*x for x in r] == terms
        q = abs(u)
        fac = factors(q,r)
        result = scan(q,v,fac) if fac else ("factorization uncertified",)
        print(I,m,"q bits",q.bit_length(),result,flush=True)
```
