```python
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, prod
from bisect import bisect_left, bisect_right
from sympy import factorint, integer_nthroot, isprime

@lru_cache(None)
def prime_certificate(p):
    if p < 2**64:
        return bool(isprime(p))
    if not isprime(p):
        return False
    known = 1
    for l,e in factorint(p-1,limit=30000).items():
        l = int(l)
        if prime_certificate(l) and any(
            pow(a,p-1,p) == 1 and gcd(pow(a,(p-1)//l,p)-1,p) == 1
            for a in range(2,70)
        ):
            known *= l**int(e)
            if known*known > p:
                return True
    return False

def prime_powers(q,roots):
    parts = [q]
    for j,x in enumerate(roots):
        for y in roots[:j]:
            for z in (x+y,x-y):
                pieces = []
                for n in parts:
                    g = gcd(z,n)
                    pieces.extend((g,n//g) if 1 < g < n else (n,))
                parts = pieces
    fac = {}
    for n in set(parts):
        for p,e in factorint(n,limit=30000).items():
            p = int(p)
            if prime_certificate(p):
                fac[p] = fac.get(p,0)+int(e)*parts.count(n)
    assert q % prod(p**e for p,e in fac.items()) == 0
    return fac

def parameter(I,d,m):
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
    if I == (1,2,15):
        S,R = (F(720),F(19950)),(F(34),F(-336 if m>0 else 336))
    else:
        S,R = None,(F(0),F(isqrt(prod(e))))
    for _ in range(abs(m)): S = add(S,R)
    assert S is not None
    x,y = S
    assert y*y == prod(x+t for t in e)
    f = x/d
    return f.numerator,f.denominator

def benchmark_span(k):
    b = 3*k-(2 if k%2 else 1)
    return (b*b-1)//24

def test(q,v,fac,verbose):
    r = isqrt(v)
    assert gcd(q,r) == 1
    components = []
    for p,e in fac.items():
        n = p**e
        loc = {r%n,(-r)%n}
        if p == 2 and e >= 3:
            loc |= {(z+n//2)%n for z in loc}
        cost = len(loc).bit_length()-1
        components.append((n,sorted(loc),cost))
    components.sort(key=lambda t:(t[2]==0,t[0]**(2//max(1,t[2]))),reverse=True)

    # A divisor L of q suffices for the tail. With H root residues mod L,
    # k > H consecutive roots have width >= t*L, t=floor((k-1)/H).
    # If 2L^2 >= 3qH^2, their square span is >= q*3k^2/8.
    L,H = 1,1
    for n,loc,cost in components:
        L *= n
        H *= len(loc)
        if 2*L*L >= 3*q*H*H:
            break
    else:
        return ("insufficient certified divisor",L.bit_length(),H)
    B = benchmark_span(H)
    # For five roots of width W, (q/gcd(q,2))^4 divides the product
    # of their ten differences, since each prime power has two signs
    # (at 2 use the modulus 2^(e-1)). Hence W^5 >= (q/gcd(q,2))^2.
    w,exact = integer_nthroot((q//gcd(q,2))**2,5)
    w = int(w)+(not exact)
    U = q*B//w
    # Any winning block with 5 <= k <= H lies entirely in [0,U]:
    # its square span is < q*B and is >= w times its largest root.
    M,h = 1,1
    choices = []
    for j,(n,loc,cost) in enumerate(components,1):
        M *= n
        h *= len(loc)
        if U < M and h <= 2**36:
            score = 2*isqrt(h)+4*((U+1)*h//M)
            choices.append((score,j,M,h))
    for _,j,M,h in sorted(choices):
        halves = [[0],[0]]
        for n,loc,cost in components[:j]:
            lift = (M//n)*pow(M//n,-1,n)
            shifts = [z*lift%M for z in loc]
            b = int(len(halves[0]) > len(halves[1]))
            halves[b] = [(x+y)%M for x in halves[b] for y in shifts]
        a,c = halves
        c.sort()
        cc = [z-M for z in c]+c
        roots = []
        visits = 0
        for x in a:
            i = bisect_left(cc,-x)
            z = bisect_right(cc,U-x,i)
            visits += z-i
            if visits > 1000000:
                break
            for y in cc[i:z]:
                s = x+y
                if (s*s-v)%q == 0:
                    roots.append(s)
        else:
            roots.sort()
            assert len(roots)==len(set(roots)) and all(0<=s<=U for s in roots)
            if verbose:
                print("priority certificate: q,v%q,L,H,B,w,U,M,prefix roots =",
                      q,v%q,L,H,B,w,U,M,roots,flush=True)
            sq = [s*s for s in roots]
            for k in range(5,min(H,len(sq))+1):
                lim = q*benchmark_span(k)
                for i in range(len(sq)-k+1):
                    delta = sq[i+k-1]-sq[i]
                    if delta < lim:
                        N = max(6,delta//q+1)
                        top = isqrt(1+24*(N-1))
                        bench = (top+5)//6+(top+1)//6
                        assert delta%q==0 and k>bench
                        return ("COUNTEREXAMPLE",N,q,sq[i],roots[i:i+k],bench)
            return ("all N clear",H,visits,len(roots))
    return ("no affordable prefix sieve",H,U.bit_length())

jobs = [((2,3,6),36,[19,21,23,25]),((1,2,4),8,[21,23,25]),
        ((1,3,7),21,[21,23,25]),((1,2,5),10,[21,23,25]),
        ((1,2,15),30,[-10,10,-11,11,-12,12])]
for I,d,ms in jobs:
    for m in ms:
        u,v = parameter(I,d,m)
        terms = [v+i*u for i in (0,)+I]
        planted = [isqrt(z) for z in terms]
        assert [x*x for x in planted] == terms
        q = abs(u)
        result = test(q,v,prime_powers(q,planted),I==(2,3,6) and m==19)
        print(I,m,"q bits",q.bit_length(),result,flush=True)
        if result[0]=="COUNTEREXAMPLE":
            raise SystemExit
```
