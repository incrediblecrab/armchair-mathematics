```python
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, lcm
from collections import Counter
from sympy import factorint, sqrt_mod

# Try to exhaust the 31 deficient first-triple curves by the Cassels pairing
# on their 2-Selmer groups. A nonzero pairing lowers the rank bound by two.
deficient = {
    7:[(6,7)], 11:[(2,3),(10,11)], 13:[(3,4),(6,9),(8,10)],
    14:[(7,8)], 17:[(1,2),(2,6),(4,8),(7,10),(8,10)],
    19:[(3,7),(6,7),(2,8),(6,9),(10,11)],
    22:[(4,6),(7,11)], 23:[(4,6),(7,8),(3,9)],
    26:[(4,5),(6,8)], 29:[(1,5),(5,6),(7,8),(4,9),(7,9),(4,10),(9,10)]
}

def lc(z,p):
    assert z
    k = 0
    while z%p==0:
        k ^= 1
        z //= p
    if p==2:
        return k | ((z%8//2)<<1)
    return k | (2*int(pow(z%p,(p-1)//2,p)!=1))

def samples(A,B,p):
    for v in (1,p,p*p,p**3):
        for t in range(14):
            for center in (0,-A*v*v,-B*v*v):
                for k in range(1,max(16,2*p)+1):
                    u = center+p**t*k
                    w = (u,u+A*v*v,u+B*v*v)
                    if gcd(u,v)==1 and all(w):
                        yield v,w

def image(A,B,p):
    h = 3 if p==2 else 2
    sp = {0}
    def record(w):
        a,b,c = (lc(x,p) for x in w)
        if a^b^c==0:
            k = a | (b<<h)
            sp.update(x^k for x in list(sp))
    for j,u in enumerate((0,-A,-B)):
        w = [u,u+A,u+B]
        w[j] = w[(j+1)%3]*w[(j+2)%3]
        record(w)
    if len(sp)<2**h:
        for v,w in samples(A,B,p):
            record(w)
            if len(sp)==2**h: break
    assert len(sp)==2**h
    return sp

def sfdiv(n):
    s = [1]
    for p in factorint(n): s += [p*x for x in s]
    return s

def sf(n):
    r = 1
    for p,e in factorint(n).items():
        if e%2: r *= p
    return r

def star(x,y):
    g = gcd(x,y)
    return (x//g)*(y//g)

def representatives(A,B,ps):
    # A sign-changing rational 2-torsion translate makes all three
    # squareclasses positive. The remaining positive torsion class is x=0.
    images = {p:image(A,B,p) for p in ps}
    T = (sf(A*B),sf(A),sf(B))
    assert T!=(1,1,1)
    reps = set()
    for a,b in product(sfdiv(A*B),sfdiv(A*(B-A))):
        c = star(a,b)
        if B*(B-A)%c: continue
        if all((lc(a,p) | (lc(b,p)<<(3 if p==2 else 2))) in images[p] for p in ps):
            C = (a,b,c)
            other = tuple(star(x,y) for x,y in zip(C,T))
            reps.add(min((C,other),key=lambda t:(max(t),sum(t),t)))
    return sorted(reps-{(1,1,1)},key=lambda t:(max(t),sum(t),t))

@lru_cache(None)
def tangent(S,T,h):
    # Conic h V^2 + S U^2 - T W^2 = 0, primitive integral base point.
    for H in (32,128,512,1024):
        for V in range(H+1):
            for U in range(H+1):
                f = h*V*V+S*U*U
                if f<0 or f%T: continue
                W = isqrt(f//T)
                if T*W*W==f and gcd(gcd(V,U),W)==1:
                    return (h*V,S*U,-T*W)
    raise ArithmeticError(("no conic base",S,T,h))

def ordunit(x,p):
    assert x
    n = 0
    while x%p==0:
        x //= p
        n += 1
    return n,x

def hilbertbit(a,b,p):
    k,u = ordunit(a,p)
    m,v = ordunit(b,p)
    if p==2:
        return (((u-1)//2)*((v-1)//2)+k*((v*v-1)//8)+m*((u*u-1)//8))%2
    return (k*m*((p-1)//2)+m*int(pow(u%p,(p-1)//2,p)!=1)
            +k*int(pow(v%p,(p-1)//2,p)!=1))%2

@lru_cache(None)
def linear_values(A,B,C,p):
    shifts = (0,A,B)
    forms = []
    for i in range(3):
        j,k = (i+1)%3,(i+2)%3
        forms.append(tangent(C[j],C[k],shifts[k]-shifts[j]))
    D = lcm(*C)
    for v,w in samples(A,B,p):
        if any(lc(x*b,p) for x,b in zip(w,C)): continue
        for precision in (12,24):
            mod = p**precision
            roots = []
            for x,b in zip(w,C):
                e,unit = ordunit(x*b,p)
                r = sqrt_mod(unit,mod)
                assert e%2==0 and r is not None
                roots.append((D//b)*p**(e//2)*int(r)%mod)
            V = v*D
            for signs in product((1,-1),repeat=3):
                r = [x*s for x,s in zip(roots,signs)]
                L = tuple((h*V+S*r[(i+1)%3]+T*r[(i+2)%3])%mod
                          for i,(h,S,T) in enumerate(forms))
                # Enough precision to determine every Hilbert symbol.
                if all(x%(mod//(4 if p==2 else 1)) for x in L):
                    return L
    raise ArithmeticError(("no usable local point",A,B,C,p))

def pairing(A,B,C,Cp,ps):
    # Each tangent is primitive at good odd primes and meets its smooth
    # conic doubly, hence contributes an even valuation there. At infinity
    # the second Hilbert arguments are positive.
    bad = []
    for p in ps:
        if all(lc(b,p)==0 for b in Cp): continue
        L = linear_values(A,B,C,p)
        if sum(hilbertbit(x,b,p) for x,b in zip(L,Cp))%2: bad.append(p)
    return bad

ranks = Counter()
missing = []
examples = {}
for d,pairs in deficient.items():
    for i,K in pairs:
        A,B = d*i,d*K
        ps = sorted(factorint(2*A*B*(B-A)))
        R = representatives(A,B,ps)
        upper = (len(R)+1).bit_length()-1
        assert len(R)+1==2**upper and upper==(3 if (d,i,K)==(19,10,11) else 2)
        for C,Cp in combinations(R,2):
            bad = pairing(A,B,C,Cp,ps)
            if len(bad)%2:
                reverse = pairing(A,B,Cp,C,ps)
                assert len(reverse)%2==1
                assert len(pairing(A,B,C,C,ps))%2==len(pairing(A,B,Cp,Cp,ps))%2==0
                ranks[upper-2] += 1
                examples.setdefault(upper-2,(d,i,K,C,Cp,bad,reverse))
                break
        else:
            missing.append((d,i,K))
print("Deficient curves with exact ranks from a nonzero Cassels pairing:",sorted(ranks.items()))
print("Witnesses (d,i,K, two Selmer triples, odd-symbol primes in each direction):",examples)
print("Curves with no nonzero pairing found:",missing)
```
