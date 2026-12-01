```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from collections import defaultdict
from fractions import Fraction
import sympy as sp

pairs = (3, 12, 48, 192)
bad = {pairs[i] | pairs[j] for i, j in ((0,1),(0,2),(0,3),(1,2),(1,3))}
bases = [b for b in range(256) if b.bit_count() == 4 and b not in bad]
assert len(bases) == 65
vr = [max((s & b).bit_count() for b in bases) for s in range(256)]

# Pack polynomial coefficients by exact evaluation at B. In the chain
# expansion of F*(0,W), summed over W, chains of length l are determined
# by the first-entry time (or absence) of each labeled copy. Their number
# is <= (l+1)^n. Each chain weight has coefficient 1-norm <= 2^r.
B = 1 << 80
t = sp.Symbol("t")

def compute(k):
    n, r = sum(k), sum(k)-4
    bound = (r+1)**(n+1) * 2**r
    assert 2*bound < B
    dims = tuple(h+1 for h in k)
    stride = [prod(dims[e+1:]) for e in range(8)]
    coords = list(product(*(range(d) for d in dims)))
    N = len(coords)
    rank = []
    mu = 0
    for c in coords:
        s = sum((v < h) << e for e, (v,h) in enumerate(zip(c,k)))
        size = sum(c)
        j = size - 4 + vr[s]
        rank.append(j)
        if j == r:
            mu += (-1)**size * prod(comb(h,v) for h,v in zip(k,c))
    lev = [[] for _ in range(r+1)]
    nf = 0
    for i,c in enumerate(coords):
        if all(v == h or rank[i+p] > rank[i] for v,h,p in zip(c,k,stride)):
            lev[rank[i]].append(i)
            nf += prod(comb(h,v) for h,v in zip(k,c))
    assert lev[0] == [0] and lev[-1] == [N-1]

    # Sum over the actual subflats of a fixed flat, not just their types.
    # In a two-copy coordinate the transform is (a,b,c)->(a,a+b,a+2b+c).
    def lower_sums(z):
        for d,p in zip(dims,stride):
            for start in range(0,N,d*p):
                for i in range(start,start+p):
                    if d == 3:
                        z[i+2*p] += z[i] + 2*z[i+p]
                    z[i+p] += z[i]

    C = [(-1)**q * sum(B**h for h in range(q+1)) for q in range(r+1)]
    F = [0]*N
    F[0] = 1
    H = revH = 0
    for j,ids in enumerate(lev):
        z = [0]*N
        for i in ids:
            z[i] = F[i]
        lower_sums(z)
        q = r-j
        H += (-B)**q * z[-1]        # Prop. 4.7
        revH += (-1)**q * z[-1]     # second identity of Prop. 4.7
        for h in range(j+1,r+1):
            factor = C[h-j]
            for i in lev[h]:
                F[i] -= factor*z[i]  # bottom-row inversion, Prop. 4.6
    assert B*H == revH
    hpoly = []
    for _ in range(r):
        a = (H+B//2) % B - B//2
        assert abs(a) <= bound
        hpoly.append(a)
        H = (H-a)//B
    assert H == 0 and hpoly == hpoly[::-1] and hpoly[0] == (-1)**r*mu > 0
    G = []
    d = r-1
    for j in range(d//2+1):
        a = hpoly[j]
        G.append(a)
        for i in range(d-2*j+1):
            hpoly[j+i] -= a*comb(d-2*j,i)
    assert not any(hpoly)
    while G[-1] == 0:
        G.pop()
    return r,nf,G

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    p = sp.Poly.from_list(g[::-1],t,domain=sp.QQ)
    sf = p.sqf_part()
    seq = sf.sturm()
    return (p.degree(),sf.degree(),
            variations([(-1)**f.degree()*sp.sign(f.LC()) for f in seq]),
            variations([sp.sign(f.eval(0)) for f in seq]))

patterns = list(combinations_with_replacement(range(3),2))
rows = defaultdict(list)
covered = 0
print("doubled counts ABCD; rank; labeled flats; G ascending; degree,sqfdegree,V(-inf),V(0)",flush=True)
for (a,b),(c,d) in product(patterns,repeat=2):
    profile = (a,b,c,d)
    k = tuple(h for v in profile for h in [2]*v+[1]*(2-v))
    r,nf,g = compute(k)
    cert = sturm(g)
    weight = (1+(a!=b))*(1+(c!=d))*prod(comb(2,v) for v in profile)
    covered += weight
    rows[r].append((profile,g,cert,weight))
    print(profile,r,nf,g,cert,flush=True)
    if cert[2]-cert[3] < cert[1]:
        print("DEFICIT k =",k,flush=True)
assert covered == 256 and sum(map(len,rows.values())) == 36

def sign_at(g,x):
    a,b = x.numerator,x.denominator
    v = sum(c*a**i*b**(len(g)-1-i) for i,c in enumerate(g))
    return (v>0)-(v<0)

for r,group in sorted(rows.items()):
    m = len(group[0][1])-1
    sign = (-1)**m
    separators = []
    for e in range(12,-40,-1):
        if len(separators) == m-1:
            break
        x = -Fraction(2)**e
        if all(sign_at(g,x) == -sign for _,g,_,_ in group):
            separators.append(str(x))
            sign = -sign
    print("rank",r,"profiles",len(group),"labeled",sum(w for *_,w in group),
          "Sturm tuples",sorted({cert for _,_,cert,_ in group}),
          "common negative separators",separators,
          "complete",len(separators)==m-1,flush=True)
```
