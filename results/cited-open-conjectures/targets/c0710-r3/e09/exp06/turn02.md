```python
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod
from sympy import factorint

def basis(vectors):
    piv = {}
    for w in vectors:
        while w:
            j = w.bit_length()-1
            if j not in piv:
                piv[j] = w
                break
            w ^= piv[j]
    return tuple(piv[j] for j in sorted(piv, reverse=True))

def span(vectors):
    S = {0}
    for v in vectors:
        S |= {w ^ v for w in S}
    return S

def sf(n):
    return (-1 if n < 0 else 1)*prod(int(p) for p,e in factorint(abs(n)).items() if e%2)

def components(x, roots):
    D = [x-e for e in roots]
    if 0 in D:
        j = D.index(0)
        D[j] = prod(d for i,d in enumerate(D) if i != j)
    return D

def local_class(z, p):
    z = F(z)
    a, b = z.numerator, z.denominator
    assert a
    v = 0
    while a%p == 0:
        a //= p
        v += 1
    while b%p == 0:
        b //= p
        v -= 1
    if p == 2:
        u = a*pow(b,-1,8)%8
        return (v%2)*4 + {1:0, 3:1, 5:2, 7:3}[u]
    u = a*pow(b,-1,p)%p
    return (v%2)*2 + int(pow(u,(p-1)//2,p) != 1)

def local_image(roots, p):
    width = 3 if p == 2 else 2
    target = 3 if p == 2 else 2
    witnesses = []
    S = {0}
    def xs():
        yield from roots
        for den in ([1,4,16] if p == 2 else [1,p*p]):
            for k in range(0, 4*p*p+100):
                for e in (0,*roots):
                    yield F(e*den+k, den)
                    yield F(e*den-k, den)
    for x in xs():
        D = components(x, roots)
        a,b,c = [local_class(d,p) for d in D]
        if a ^ b ^ c: continue
        w = (a << width) | b
        if w in S: continue
        witnesses.append((x,w))
        S |= {s ^ w for s in S}
        if len(witnesses) == target:
            return S, witnesses
    raise ArithmeticError(("local image incomplete", roots, p, witnesses))

def signed_divisors(primes, signs):
    return [s*prod(p for j,p in enumerate(primes) if mask>>j&1)
            for s in signs for mask in range(1<<len(primes))]

for name, roots, marked in [('E1', (-200,-75,-24), (0,600)),
                             ('E2', (196,441,900), (1764,42336))]:
    assert marked[1]**2 == prod(marked[0]-e for e in roots)
    supports = [sorted(factorint(abs(prod(e-f for f in roots if f != e)))) for e in roots]
    places = sorted({2}.union(*supports))
    print(name, "support by component", supports)
    images = {}
    for p in places:
        S, witnesses = local_image(roots,p)
        images[p] = S
        print("p,local independent (x,squareclass code):",p,[(str(x),w) for x,w in witnesses])
    def passes(a,b):
        for p,S in images.items():
            w = (local_class(a,p) << (3 if p==2 else 2)) | local_class(b,p)
            if w not in S: return False
        return True
    D3 = set(signed_divisors(supports[2], [1,-1]))
    sel = sorted((a,b) for a in signed_divisors(supports[0],[1])
                 for b in signed_divisors(supports[1],[1,-1])
                 if sf(a*b) in D3 and passes(a,b))
    print("every globally admissible pair",len(sel),sel)
    def kum(x):
        return tuple(sf(int(v)) for v in components(x,roots)[:2])
    tors = {(1,1)} | {kum(x) for x in roots}
    def times(v,w):
        return tuple(sf(i*j) for i,j in zip(v,w))
    G = tors | {times(t,kum(marked[0])) for t in tors}
    print("torsion images",sorted(tors),"marked image",kum(marked[0]),"combined size",len(G))
    # Search for independent rational Kummer classes; the square denominator
    # does not change any component of the global Kummer map.
    witnesses = []
    if len(G) < len(sel):
        for d in range(1,21):
            if len(G)==len(sel): break
            for n in range(roots[0]*d*d, max(50000, roots[2]*d*d+10000)+1):
                if gcd(n,d)!=1: continue
                ds = [n-e*d*d for e in roots]
                y2 = prod(ds)
                if y2<=0 or isqrt(y2)**2 != y2: continue
                c = (sf(ds[0]),sf(ds[1]))
                if c in G: continue
                witnesses.append((str(F(n,d*d)),str(F(isqrt(y2),d**3)),c))
                G |= {times(t,c) for t in G}
                if len(G)==len(sel): break
    assert G <= set(sel)
    print("extra independent classes/points",witnesses)
    print("rank lower, upper",len(G).bit_length()-3,len(sel).bit_length()-3)
```
