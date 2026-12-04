```python
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, prod
from bisect import bisect_left, bisect_right
from sympy import factorint, integer_nthroot, isprime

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
    x,y = S
    assert y*y == prod(x+t for t in e)
    f = x/d
    u,v = f.numerator,f.denominator
    terms = [v+i*u for i in (0,)+I]
    roots = [isqrt(z) for z in terms]
    assert [r*r for r in roots] == terms and gcd(u,v) == 1
    return abs(u),v,roots

def B(k):
    r = 3*k-(2 if k%2 else 1)
    return (r*r-1)//24

# For the smaller new steps, determine even the lengths that tie, rather
# than beat, the benchmark. B(k)+1 is its first length with k squares.
curves = [((2,3,6),36),((1,2,4),8),((1,3,7),21),
          ((1,2,5),10),((1,2,15),30)]
for I,d in curves:
    ms = range(-12,13) if I==(1,2,15) else range(3,26,2)
    for m in ms:
        q,v,planted = parameter(I,d,m)
        a = v%q
        if q > 10**7 or (q,a) in {(24,1),(120,49)}: continue
        residues = [r for r in range(q) if r*r%q == a]
        h = len(residues)
        assert 8*q > 3*h*h
        t = 1
        while 8*q*t*t < 3*(h*(t+1)+1)**2: t += 1
        # For k>t*h the minimum span is already greater than B(k+1),
        # by applying the stopping inequality at floor((k-1)/h) >= t.
        rr = [j*q+r for j in range(t+3) for r in residues]
        sq = [r*r for r in rr]
        ties = []
        for k in range(4,t*h+1):
            delta,i = min((sq[i+k-1]-sq[i],i) for i in range(h))
            assert delta%q == 0
            N = max(6,delta//q+1)
            if N <= B(k):
                print("COUNTEREXAMPLE",N,q,sq[i],rr[i:i+k],k,flush=True)
                raise SystemExit
            if N <= B(k+1):
                ties.append((k,N,B(k+1)))
            if q==280 and k in (4,5):
                print("q=280 shortest:",k,delta//q+1,rr[i:i+k],flush=True)
        print("all ties (k,first N,last N):",I,m,(q,a),ties,flush=True)

@lru_cache(None)
def proved_prime(p):
    if p < 2**64: return bool(isprime(p))
    if not isprime(p): return False
    known = 1
    for l,e in factorint(p-1,limit=12000).items():
        l = int(l)
        if proved_prime(l) and any(pow(a,p-1,p)==1 and
                gcd(pow(a,(p-1)//l,p)-1,p)==1 for a in range(2,70)):
            known *= l**int(e)
            if known*known > p: return True
    return False

def components(q,r):
    parts = [q]
    for j,x in enumerate(r):
        for y in r[:j]:
            for z in (x+y,x-y):
                nxt = []
                for n in parts:
                    g = gcd(z,n)
                    nxt.extend((g,n//g) if 1<g<n else (n,))
                parts = nxt
    fac = {}
    for c in set(parts):
        for p,e in factorint(c,limit=12000).items():
            p = int(p)
            if proved_prime(p):
                fac[p] = fac.get(p,0)+int(e)*parts.count(c)
    assert q%prod(p**e for p,e in fac.items())==0
    comps = []
    for p,e in fac.items():
        n = p**e
        loc = {r[0]%n,-r[0]%n}
        if p==2 and e>=3: loc |= {(z+n//2)%n for z in loc}
        comps.append((n,sorted(loc)))
    return sorted(comps,key=lambda z:(len(z[1])==1,
                  z[0]**(2 if len(z[1])<=2 else 1)),reverse=True)

def extended(q,v,r):
    comp = components(q,r)
    L,H = 1,1
    for n,loc in comp:
        L *= n
        H *= len(loc)
        if 2*L*L >= 3*q*H*H: break
    else:
        return ("insufficient divisor",L.bit_length(),H)
    w,exact = integer_nthroot((q//gcd(q,2))**2,5)
    w = int(w)+(not exact)
    U = q*B(H)//w
    opts = []
    M,h = 1,1
    for j,(n,loc) in enumerate(comp,1):
        M *= n
        h *= len(loc)
        if U<M and h<=2**34:
            opts.append((2*isqrt(h)+4*((U+1)*h//M),j,M))
    for _,j,M in sorted(opts):
        halves = [[0],[0]]
        for n,loc in comp[:j]:
            lift = M//n*pow(M//n,-1,n)
            shifts = [s*lift%M for s in loc]
            b = int(len(halves[0])>len(halves[1]))
            halves[b] = [(x+y)%M for x in halves[b] for y in shifts]
        a,c = halves
        c.sort()
        cc = [s-M for s in c]+c
        roots = []
        visits = 0
        for x in a:
            lo = bisect_left(cc,-x)
            hi = bisect_right(cc,U-x,lo)
            visits += hi-lo
            if visits>200000: break
            roots.extend(x+y for y in cc[lo:hi] if ((x+y)**2-v)%q==0)
        else:
            roots.sort()
            assert len(roots)==len(set(roots)) and all(0<=s<=U for s in roots)
            sq = [s*s for s in roots]
            for k in range(5,min(H,len(sq))+1):
                for i in range(len(sq)-k+1):
                    delta = sq[i+k-1]-sq[i]
                    if delta < q*B(k):
                        N = max(6,delta//q+1)
                        top = isqrt(1+24*(N-1))
                        bench = (top+5)//6+(top+1)//6
                        assert delta%q==0 and k>bench
                        return ("COUNTEREXAMPLE",N,q,sq[i],roots[i:i+k],bench)
            return ("all N clear",H,visits,len(roots))
    return ("no affordable prefix",H)

for m in range(27,40,2):
    q,v,r = parameter((2,3,6),36,m)
    result = extended(q,v,r)
    print("priority extension m =",m,"q bits =",q.bit_length(),result,flush=True)
    if result[0]=="COUNTEREXAMPLE": break
```
