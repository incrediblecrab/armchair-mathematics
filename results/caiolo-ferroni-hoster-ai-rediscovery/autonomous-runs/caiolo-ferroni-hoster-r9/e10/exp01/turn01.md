```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, gcd
from fractions import Fraction

@cache
def gb(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(n-1, k-1) + (gb(n-1, k) << k)

@cache
def spaces(d):
    # Bit v records whether the binary vector v is in the subspace.
    out = []
    for a in range(d+1):
        for piv in combinations(range(d), a):
            rows = []
            for p in piv:
                free = [i for i in range(p) if i not in piv]
                rows.append([2**p + sum(1 << i for i in S)
                             for j in range(len(free)+1)
                             for S in combinations(free, j)])
            for basis in product(*rows):
                words = [0]
                for b in basis:
                    words += [v ^ b for v in words]
                out.append((a, sum(1 << v for v in words)))
    assert len(out) == sum(gb(d,a) for a in range(d+1))
    return out

@cache
def subs(i):
    return tuple(s for s in range(i+1) if s & i == s)

def core_hist(B):
    m = len(B)
    full = (1 << m)-1
    U = [0]*(full+1)
    for s in range(1,full+1):
        lo = s & -s
        U[s] = U[s^lo] | B[lo.bit_length()-1]
    d = U[full].bit_length()
    assert U[full] == (1 << d)-1
    dim = [v.bit_count() for v in U]
    points = [sum(1 << v for v in range(1 << d) if v & u == v) for u in U]
    hist = [Counter() for _ in U]
    for a, A in spaces(d):
        h = [(A & p).bit_count().bit_length()-1 for p in points]
        contained = sum(1 << i for i in range(m) if h[1<<i] == dim[1<<i])
        bad = [s for s in range(1,full+1) if dim[s]-h[s] <= s.bit_count()]
        for I in range(full+1):
            if h[I] != a:
                continue
            J = I & contained
            rest = I ^ J
            # A is closed iff every nonempty S in rest has dim((A+B_S)/A)>|S|.
            if not any(s & rest == s for s in bad):
                hist[I][a,J] += 1
    assert all(H.get((0,0)) == 1 for H in hist)
    return dim, hist

@cache
def geom(h):
    # Gamma polynomial of 1+x+...+x^h, in formal degree h.
    return tuple((-1)**i * comb(h-i,i) for i in range(h//2+1))

@cache
def mul_geom(p,h):
    ans = [0]*(len(p)+len(geom(h))-1)
    for i,c in enumerate(p):
        for j,b in enumerate(geom(h)):
            ans[i+j] += c*b
    return tuple(ans)

def addto(p,v,b):
    for i,x in enumerate(v):
        p[i] += x*b

def profiles(B, R=15):
    dim,H = core_hist(B)
    full = len(dim)-1
    m = len(B)
    F = {}
    for I in range(full+1):
        b = dim[I]
        for w in range(b,R+I.bit_count()):
            s = w-I.bit_count()
            if s == 0:
                assert I == w == 0
                F[I,w] = (1,)
                continue
            f = [0]*(s//2+1)
            for (a,J),c in H[I].items():
                for k in range(min(w-b,w-1-a)+1):
                    u = a+k
                    h = s-u+J.bit_count()
                    assert h > 0
                    mult = c*gb(w-b,k) << (k*(b-a))
                    addto(f,mul_geom(F[J,u],h),(-1)**(h+1)*mult)
            F[I,w] = tuple(f)
    # e=n-r-m. Row l multiplies [e choose l]_2 in the exact gamma polynomial.
    out = {}
    for r in range(7,R+1):
        b = dim[full]
        base = r+m-b
        P = [[0]*((r-1)//2+1) for _ in range(r)]
        for (a,J),c in H[full].items():
            for k in range(r-a+J.bit_count()):
                u = a+k
                h = r-u+J.bit_count()
                v = mul_geom(F[J,u],h-1)
                coeff = (-1)**(h+1)*c << (k*(b-a))
                for l in range(max(0,k-base),k+1):
                    mult = gb(base,k-l) << (l*(base-k+l))
                    addto(P[l],v,coeff*mult)
        out[r] = P
    return out

def neg_eval(p,a,b):
    # b^deg(p) * p(-a/b), exactly.
    v, power = p[-1], b
    for c in p[-2::-1]:
        v = -a*v + c*power
        power *= b
    return v

grid = sorted({Fraction(16+j,16) * Fraction(2)**k
               for k in range(-18,17) for j in range(16)})

def separators(P):
    deg = len(P[0])-1
    if not all(p[0]>0 and p[-1]>0 for p in P):
        return None
    sep = []
    for x in grid:
        s = (-1)**(len(sep)+1)
        if all(s*neg_eval(p,x.numerator,x.denominator)>0 for p in P):
            sep.append(x)
            if len(sep) == deg-1:
                return sep
    return None

def exact_count(p):
    import sympy as sp
    x = sp.Symbol("t")
    f = sp.Poly.from_list(list(reversed(p)),x,domain=sp.ZZ)
    return (f.degree(), f.gcd(f.diff()).degree(), f.count_roots(-sp.oo,0),
            f.eval(0) == 0)

def at(P,e):
    return tuple(sum(gb(e,l)*p[i] for l,p in enumerate(P))
                 for i in range(len(P[0])))

def mask(s):
    return sum(1 << (int(i)-1) for i in s)

cases = [
    ("123","345"), ("1234","2345"), ("123","234","345"),
    ("123","145","245"), ("1234","1235","1245"),
    ("1234","3456"), ("123","345","156"), ("1234","2356","1456"),
    ("1234","4567"), ("123","345","567"), ("1234","3456","1467"),
    ("12345","23456","34567"),
]
for case in cases:
    P = profiles(tuple(map(mask,case)))
    successes, finite, failed = [], 0, []
    for r,rows in P.items():
        sep = separators(rows)
        if sep is not None:
            successes.append(r)
        else:
            for e in (0,1,2,4,8,16,32):
                p = at(rows,e)
                cert = exact_count(p)
                if cert != ((r-1)//2,0,(r-1)//2,False):
                    failed.append((r,r+len(case)+e,p,cert))
                finite += 1
        if case == ("123","234","345") and r == 7:
            print("sample",case,"r,n",r,r+len(case),"G ascending",rows[0],
                  "Sturm (degree,gcd,negative,zero)",exact_count(rows[0]),
                  "common separators |t|",sep,flush=True)
    print(case,"ranks certified for EVERY n>=r+m:",successes,
          "additional finite Sturm tests:",finite,"exceptions:",failed,flush=True)
```
