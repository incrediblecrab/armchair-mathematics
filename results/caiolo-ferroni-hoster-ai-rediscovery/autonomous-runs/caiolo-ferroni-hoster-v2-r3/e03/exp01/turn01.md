```python
from functools import cache
from fractions import Fraction
from itertools import accumulate, product
from math import comb

# Solve W b = Y[:,top]. For a proper flat of corank d, the top term
# after moving W[F,top] to the right is (-1)^(d+1) (1+...+x^(d-1)).
def solve(d, extensions):
    diff = [0] * (d + 1)
    diff[0] = (-1)**(d + 1)
    for gap, count, poly in extensions:
        assert len(poly) == d - gap
        c = (-1)**(gap + 1) * count
        for i, a in enumerate(poly):
            diff[i] += c*a
            diff[i + gap + 1] -= c*a
    return tuple(accumulate(diff[:-1]))

@cache
def choices(u, w):
    return [(u-i, w-j, i, i+j, comb(u,i)*comb(w,j))
            for i in range(u+1) for j in range(w+1)
            if u+w-i-j >= 2]

@cache
def tip(u, w):
    return solve(u+w-1, ((k,c,tip(a,b)) for a,b,i,k,c in choices(u,w) if k))

@cache
def partial(u, w, p):
    n = u+w
    coatoms = (1+w)*2**(u-1) if u else (1 if p else w)
    ext = [(n-1, coatoms, (1,))]
    for a,b,i,k,c in choices(u,w):
        ext.append((k+1, c, tip(a,b)))
        if k and i == 0:
            ext.append((k, c, partial(a,b,p)))
        elif i:
            for q in (0,1):
                ext.append((k, c*2**(i-1), partial(a,b,p^q)))
    return solve(n, ext)

def gamma(poly):
    assert poly == poly[::-1]
    d = len(poly)-1
    g = []
    for j in range(d//2+1):
        g.append(poly[j] - sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    return tuple(g)

@cache
def euler(r):
    if r == 1:
        return (1,)
    old = (0,) + euler(r-1) + (0,)
    return tuple((j+1)*old[j+1] + (r-j)*old[j] for j in range(r))

def line(r,s):
    return gamma(partial(r-s,s,0)), gamma(euler(r))

def at_h(g,a,h):
    return tuple(v+h*z for v,z in zip(g,a))

# Independent small-rank check: enumerate subsets and compute their binary
# ranks. Relaxing H changes only rank(H). Enumerate the resulting flats,
# count all rank-selected chains, then use flag inclusion-exclusion and 4.9.
def direct(r,s):
    v = (1<<r)-1
    cols = [v] + [1<<i for i in range(r)] + [v^(1<<i) for i in range(s,r)]
    N = 1<<len(cols)
    rank = [0]*N
    for mask in range(1,N):
        piv = [0]*r
        bits = mask
        while bits:
            bit = bits & -bits
            bits ^= bit
            z = cols[bit.bit_length()-1]
            while z:
                j = z.bit_length()-1
                if piv[j]:
                    z ^= piv[j]
                else:
                    piv[j] = z
                    rank[mask] += 1
                    break
    trans = []
    for tail in product((0,1), repeat=r-s):
        if sum(tail)%2:
            bits = (0,)*s + tail
            H = sum(1 << (1+i if not z else 1+r+i-s) for i,z in enumerate(bits))
            assert rank[H] == r-1
            trans.append(H)
    g,a = line(r,s)
    results = []
    prev = 0
    for h in sorted({0, 1, len(trans)//2, len(trans)}):
        for H in trans[prev:h]:
            rank[H] = r
        prev = h
        flats = []
        for F in range(N):
            rem = (N-1)^F
            while rem:
                b = rem & -rem
                if rank[F|b] == rank[F]:
                    break
                rem ^= b
            else:
                flats.append(F)
        chains = {0:{0:1}}
        for F in flats[1:]:
            mark = 0 if rank[F] == r else 1<<(rank[F]-1)
            counts = {}
            for S,table in chains.items():
                if S & F == S:
                    for mask,c in table.items():
                        key = mask|mark
                        counts[key] = counts.get(key,0)+c
            chains[F] = counts
        B = 1<<(r-1)
        beta = [chains[N-1].get(i,0) for i in range(B)]
        for j in range(r-1):
            b = 1<<j
            for mask in range(B):
                if mask&b:
                    beta[mask] -= beta[mask^b]
        actual = [0]*len(g)
        for mask in range(B//2):
            if not (mask & (mask<<1)):
                actual[mask.bit_count()] += beta[(B-1)^mask]
        assert tuple(actual) == at_h(g,a,h), (r,s,h,actual,g,a)
        results.append((h,len(flats),sum(rank[F]==r-1 for F in flats)))
    return results

direct_count = 0
for r in (4,5,6,7):
    for s in (range(1,r-1) if r<7 else (1,3,5)):
        checks = direct(r,s)
        direct_count += len(checks)
        if (r,s)==(7,3):
            print("direct (7,3): (h, flats, coatoms)",checks)
print("independent direct checks:", direct_count)

def value(g,t):
    # Positive denominator t.denominator**deg(g) is cleared.
    a,b = t.numerator,t.denominator
    z = g[-1]
    power = b
    for c in reversed(g[:-1]):
        z = a*z + power*c
        power *= b
    return z

def mesh(r,steps):
    return [-Fraction(steps+j,steps)*Fraction(2)**e
            for e in range(-r-3,r+4) for j in range(steps)]

def separators(polys,grid):
    m = len(polys[0])-1
    assert all(len(g)==m+1 and g[0]>0 and g[-1]>0 for g in polys)
    pts = []
    for t in grid:
        if len(pts)==m-1:
            break
        sign = (-1)**(len(pts)+1)
        if all(sign*value(g,t)>0 for g in polys):
            pts.append(t)
    return pts

pairs = triples = coarse = 0
failed = []
common_by_rank = {}
for r in range(7,31):
    m = (r-1)//2
    grid = mesh(r,4)
    together = []
    for s in range(1,r-1):
        g,a = line(r,s)
        hmax = 1<<(r-s-1)
        end = at_h(g,a,hmax)
        together.extend((g,end))
        pts = separators((g,end),grid)
        if len(pts)==m-1:
            coarse += 1
        else:
            pts = separators((g,end),mesh(r,64))
        if len(pts)!=m-1:
            failed.append((r,s))
        pairs += 1
        triples += hmax+1
        if (r,s) in ((7,3),(30,1)):
            print("sample", (r,s), "hmax", hmax, "separators", list(map(str,pts)))
            if r==7:
                print("G0, increment, endpoint:", g,a,end)
                print("cleared sign values:", [(str(t),value(g,t),value(end,t)) for t in pts])
    pts = separators(together,grid)
    if len(pts)==m-1:
        common_by_rank[r] = pts
print("lines, integer triples, coarse mesh successes:", pairs,triples,coarse)
print("lines still needing discriminant/Sturm:",failed)
print("ranks with one coarse bracket system for all s and h:",list(common_by_rank))
if 30 in common_by_rank:
    print("rank 30 common separators:",list(map(str,common_by_rank[30])))
```
