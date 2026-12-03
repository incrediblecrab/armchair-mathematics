```python
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod

@cache
def ci(degrees):
    u = [1]
    for d in degrees:
        w = [0] * (len(u) + d - 1)
        for i, a in enumerate(u):
            for j in range(d):
                w[i+j] += a
        u = w
    return tuple(u)

@cache
def mac(a, i):
    ans = 0
    for j in range(i, 0, -1):
        if not a:
            break
        k = j
        while comb(k+1, j) <= a:
            k += 1
        a -= comb(k, j)
        ans += comb(k+1, j+1)
    assert a == 0
    return ans

def growth(i, a, b, n):
    if i == 0:
        return b <= n*a
    return b <= mac(a, i) - int(i >= 2 and a > 0)

def val(u, i):
    return u[i] if 0 <= i < len(u) else 0

def step(u, i, a, b):
    # Test the quotient and its reflected link in this complete intersection.
    x, y = val(u, i)-a, val(u, i+1)-b
    if min(a, b, x, y) < 0 or not growth(i, a, b, u[1]):
        return False
    j = len(u)-2-i
    return j < 0 or growth(j, y, x, u[1])

def fits(u, row):
    return all(step(u, i, a, b) for i, (a, b) in enumerate(zip(row, row[1:])))

def heights(k):
    return (0,) if k == 0 else tuple(range(1, k+1))

def mixed(n, q):
    return ci((2,)*q + (3,)*(n-q))

def cubic_cap(n, k, q):
    # k <= 2 quadrics. A pencil has one linear syzygy iff it has height one.
    # At least n-q additional independent cubics are needed for full height.
    return comb(n+2, 3) - n*k + int(k == 2 and q == 1) - (n-q)

omega = sorted((a for a in product(range(4), repeat=6)
                if sum(a) == 3 and 3 not in a[1:5]), reverse=True)
print("omega'_8, H'_8:", omega[7], sum(a*3**(4-i) for i, a in enumerate(omega[7][:5])))

u5 = ci((3,)*5)
flag = (1,5,15,15,18,21,11,7)
H = tuple(x - val(flag, 10-i) for i, x in enumerate(u5))
print("displayed terminal flag -> Hilb(R/(T)):", H)
assert H[:5] == (1,5,15,23,34)

S = ci((3,)*4)
def prefixes(p, s, e):
    for q in heights(s):
        Dci = mixed(5, q)
        for r in heights(e):
            Bci = mixed(4, r)
            if 8+s > cubic_cap(4, e, r):
                continue
            for c4 in range(1+S[4]):
                d3 = 45-p-c4
                if not 0 <= d3 <= min(23, cubic_cap(5, s, q)):
                    continue
                C = (1,4,10,8+s,c4)
                B = (1,4,10-e,8+s,c4)
                D = (1,5,15-s,d3)
                if fits(S,C) and fits(Bci,B) and fits(Dci,D):
                    yield d3, c4, Bci, Dci

def extend_display(s, d3, c4, Bci, Dci):
    @cache
    def suffix(i, c, d):
        # c=C_i=B_i, d=D_{i-1}. Impose H_{i+1}=C_{i+1}+D_i.
        if i == len(H):
            return ()
        for nc in range(min(val(S,i+1), val(Bci,i+1), val(H,i+1))+1):
            nd = val(H,i+1)-nc
            if nd > val(H,i):
                continue
            if (step(S,i,c,nc) and step(Bci,i,c,nc)
                    and step(Dci,i-1,d,nd)):
                tail = suffix(i+1,nc,nd)
                if tail is not None:
                    return (nc,) + tail
        return None
    tail = suffix(4,c4,d3)
    if tail is not None:
        C = (1,4,10,8+s,c4) + tail
        D = tuple(val(H,i+1)-C[i+1] for i in range(len(H)))
        return C, D

print("Using the prior s bounds: p=10 permits s=2; p=11 permits s=1,2.")
print("e=0 also gives the baseline split before imposing any moving-factor test.")
for p, s in ((10,2),(11,1),(11,2)):
    for e in range(s+1):
        rows = list(prefixes(p,s,e))
        pairs = sorted({(d,c) for d,c,_,_ in rows})
        print("p,s,e =", (p,s,e), "prefix (D3,C4):", pairs)
        if p == 11:
            ext = {}
            for d,c,Bci,Dci in rows:
                w = extend_display(s,d,c,Bci,Dci)
                if w is not None:
                    ext[d,c] = w
            print("  displayed terminal extensions:", sorted(ext),
                  "first (C,D):", next(iter(ext.values()), None))

# A single nonzero restricted quadric suffices to put C/(q) in (2,3,3,3).
# Compute the degree-four ceiling independently of the flag or the other quadrics.
for s in (1,2):
    possible = [c for c in range(S[4]+1)
                if fits(mixed(4,1), (1,4,9,8+s,c))]
    print("one restricted socle quadric: s, max C4 =", s, max(possible))

# If e=0 and some moving L^2 h has hbar != 0, the t^2 coefficient
# gives hbar*vbar^2 in Tbar. In characteristic two use four basis squares:
# C/(0:hbar) is then a quotient of (2,2,2,2), and C/(hbar) of (3,3,3).
b3 = ci((2,)*4)[3]
a4 = ci((3,)*3)[4]
print("moving double factor, four-square split: colon_3 <=", b3,
      "section_4 <=", a4, "so C4 <=", b3+a4)

def power_span(n, d, char):
    return sum(1 for a in product(range(d+1), repeat=n) if sum(a) == d
               and (not char or factorial(d)//prod(factorial(i) for i in a) % char))
for char in (0,2,3,5):
    print("char, dim span(vbar^2), dim span(L^3):",
          char, power_span(4,2,char), power_span(5,3,char))

# Moving L^3 in characteristic three forces all five coordinate cubes into T.
# Seven independent residue cubics then have distinct standard leading monomials.
# Compute the exact minimum quartic shadow of every possible pivot septuple.
box = list(product(range(3), repeat=5))
cub = [a for a in box if sum(a) == 3]
quart = {a:i for i,a in enumerate(a for a in box if sum(a) == 4)}
masks = []
for a in cub:
    mask = 0
    for i in range(5):
        if a[i] < 2:
            b = a[:i]+(a[i]+1,)+a[i+1:]
            mask |= 1 << quart[b]
    masks.append(mask)
best, attain, tested = len(quart)+1, 0, 0
for a,b,c,d,e,f,g in combinations(masks,7):
    n = (a|b|c|d|e|f|g).bit_count()
    tested += 1
    if n < best:
        best, attain = n, 0
    if n == best:
        attain += 1
assert tested == comb(30,7)
print("moving cube in char 3: septuples, minimum p, number attaining:",
      tested, best, attain)
```
