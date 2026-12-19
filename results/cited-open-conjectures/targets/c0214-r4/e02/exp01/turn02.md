```python
from math import factorial, prod
from fractions import Fraction
from random import Random
from time import monotonic
from collections import Counter
import sympy as sp

start = monotonic()

def cells_of(C, nu):
    return [(i, i+j) for i, b in enumerate(C)
            for j in range(nu[i] if i < len(nu) else 0, b)]

def marked_polynomial(C, nu):
    cells = cells_of(C, nu)
    n = len(cells)
    bits = {p: 1 << s for s, p in enumerate(cells)}
    corner = (0, C[0]-1)
    below = sum(bits[i,j] for i,j in cells if j == corner[1])
    above = sum(bits[i,j] for i,j in cells if i == 0)
    full = (1 << n)-1
    W = (n**n).bit_length()+1
    digit = (1 << W)-1

    def chains(exclude, reverse):
        # F_I(X) counts strict chains from empty to I by length.
        # Mobius inversion on ideals leaves only deletions of subsets of max(I).
        states = [(0, 0)]
        F = {0: 1}
        for i,j in (reversed(cells) if reverse else cells):
            b = bits[i,j]
            if b & exclude:
                continue
            d = 1 if reverse else -1
            req = bits.get((i+d,j),0) | bits.get((i,j+d),0)
            new = []
            for I,M in states:
                if I & req != req:
                    continue
                T = I | b
                K = (M & ~req) | b
                a = 0
                sub = K
                while sub:
                    if sub.bit_count() & 1:
                        a += F[T ^ sub]
                    else:
                        a -= F[T ^ sub]
                    sub = (sub-1) & K
                F[T] = (a << W) + a + ((-1)**T.bit_count() if T == K else 0)
                new.append((T,K))
            states.extend(new)
        return F

    before = chains(below, False)
    after = chains(above, True)
    packed = [0]*n
    for U, suffix in after.items():
        T = full & ~below & ~U
        v = before[T]
        prefix = v + (v >> W) if T else 1
        r = 0
        while suffix:
            packed[r] += prefix * (suffix & digit)
            suffix >>= W
            r += 1
    h = [[0]*k for k in range(n+1)]
    for r,v in enumerate(packed):
        k = r+1
        while v:
            h[k][r] = v & digit  # h(k,k-r)
            k += 1
            v >>= W

    # Evaluate the integer numerator at a power of two sufficient to recover
    # every signed coefficient. Each unsigned weight has l1 norm <= (n+2)!.
    V = (n*n * n**n * factorial(n+2)).bit_length()+2
    B = 1 << V
    A = 0
    for k in range(1,n+1):
        inside = 0
        f = 1
        for r in range(k-1,-1,-1):
            inside = (inside << V) + (r+1)*inside + h[k][r]*(k-r)*f
            f *= r
        A = (A << V) + (k+1)*A + (inside if k&1 else -inside)
    p = []
    while A:
        a = A & (B-1)
        if a >= B//2:
            a -= B
        p.append(a)
        A = (A-a) >> V
    return p or [0]

def evalp(p,x):
    val = 0
    for a in reversed(p):
        val = val*x+a
    return val

def lin(p,n,L):
    return Fraction(evalp(p,L-1), prod(range(L,L+n+1)))

def independent(lam, mu):
    cells = cells_of(lam,mu)
    bit = {c:1<<s for s,c in enumerate(cells)}
    masks = [0]
    for (i,j), b in bit.items():
        req = bit.get((i-1,j),0)|bit.get((i,j-1),0)
        masks += [I|b for I in masks if I&req == req]
    ix = {I:z for z,I in enumerate(masks)}
    edges = [[(ix[I^b],z) for z,I in enumerate(masks) if I&b and I^b in ix]
             for b in bit.values()]
    v = [1]+[0]*(len(masks)-1)
    ck = []
    for k in range(1,len(cells)+1):
        s = v[:]
        for group in edges:
            for a,b in group:
                s[b] += s[a]
        v = [y-x for x,y in zip(v,s)]
        ck.append(v[-1])
    return ck, sum(Fraction(c*(-1)**i,i+1) for i,c in enumerate(ck))

def test(C,nu,check=False):
    n = sum(C)-sum(nu)
    p = marked_polynomial(C,nu)
    if check:
        for L in (1,3):
            assert independent((C[0]+L,)+C,(C[0],)+nu)[1] == lin(p,n,L)
    root_test = min(p)<0
    candidates = {0}
    if root_test:
        roots = sp.Poly.from_list(p[::-1],gens=sp.Symbol("x")).intervals(
            inf=0,eps=sp.Rational(1,4))
        for (u,v),m in roots:
            candidates.update(range(max(0,int(sp.floor(u))-1),int(sp.ceiling(v))+2))
    for x in sorted(candidates):
        if evalp(p,x)<0:
            L = x+1
            lam,mu = (C[0]+L,)+C,(C[0],)+nu
            print("WITNESS",C,nu,L,lam,mu,lin(p,n,L),flush=True)
            ck,cert = independent(lam,mu)
            assert cert == lin(p,n,L)
            print("c_k",ck,"alternating sum",cert,flush=True)
            raise SystemExit
    return (any(evalp(p,x)==0 for x in candidates),root_test,n+1-len(p)+1,lin(p,n,96))

def qual(C,nu):
    m = len(C)
    if m-len(nu)<2 or (nu and nu[0]>=C[0]):
        return False
    v = nu+(0,)*(m-len(nu))
    if any(v[i] >= C[i] for i in range(m)) or any(v[i]>C[i+1] for i in range(m-1)):
        return False
    return sum(v[i]-v[i+1]>=2 for i in range(m-1))>=2 and sum(
        C[i]-C[i+1]>=2 for i in range(m-1))>=2

def part(mask):
    return tuple(i+1 for i in range(mask.bit_length()-1,-1,-1) if mask>>i&1)

for C,nu,expected in [((6,4,2),(),Fraction(2087,34118094920)),
                      ((8,6,5,3,1),(5,2),Fraction(927097,4220787296158290))]:
    assert test(C,nu,True)[-1] == expected
print("New Mobius-chain DP and signed-coefficient decoding match independent checks.",flush=True)

def batch(label,pairs,time_budget):
    t0 = monotonic()
    size = Counter()
    zcount = rootcount = 0
    minimum = fastest = None
    for i,(C,nu) in enumerate(pairs):
        if monotonic()-t0>time_budget:
            print(label,"partial",flush=True)
            break
        zero,roots,decay,value = test(C,nu,check=(i==0))
        n = sum(C)-sum(nu)
        size[n] += 1
        zcount += zero
        rootcount += roots
        if minimum is None or value<minimum[0]:
            minimum = (value,C,nu)
        if fastest is None or decay>fastest[0]:
            fastest = (decay,C,nu)
    print(label,"count",sum(size.values()),"size range", (min(size),max(size)) if size else None,
          "all-L integer zeros",zcount,"root tests",rootcount,
          "smallest [t] at L=96",minimum,"largest decay exponent",fastest,flush=True)

rng = Random(710)
large = set()
while len(large)<1200:
    b = rng.randrange(10,17)
    C = (b,)+part(rng.getrandbits(b-1))
    nu = part(rng.getrandbits(b-1))
    if qual(C,nu) and 20<=sum(C)-sum(nu)<=65:
        large.add((C,nu))
large = sorted(large,key=lambda pair:(sum(pair[0])-sum(pair[1]),pair))
batch("Stratified large-container sample b=10..16",large,95)

parts = [part(m) for m in range(1<<10)]
for b in range(1,11):
    if monotonic()-start>258:
        break
    pairs = sorted(((C,nu) for C in parts[1<<(b-1):1<<b] for nu in parts[:1<<(b-1)]
                    if qual(C,nu)),key=lambda pair:(sum(pair[0])-sum(pair[1]),pair))
    if pairs:
        print("qualifying families with b =",b,":",len(pairs),flush=True)
        batch(f"b={b} exhaustive",pairs,max(0,263-(monotonic()-start)))
```
