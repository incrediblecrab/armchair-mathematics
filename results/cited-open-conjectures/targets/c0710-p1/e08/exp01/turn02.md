```python
from math import gcd, isqrt, prod
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
import json, tempfile
from sympy import factorint, Poly, symbols

def sq(z):
    z = F(z)
    if z < 0:
        return None
    a, b = isqrt(z.numerator), isqrt(z.denominator)
    return F(a, b) if a*a == z.numerator and b*b == z.denominator else None

def insert(D, n):
    while n:
        k = n.bit_length()-1
        if k not in D:
            D[k] = n
            break
        n ^= D[k]

@lru_cache(None)
def primes_of(n):
    return tuple(map(int, factorint(n)))

def lc(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v ^= 1
    if p == 2:
        return 4*v + (n % 8)//2
    return 2*v + (pow(n % p, (p-1)//2, p) != 1)

@lru_cache(None)
def orth(w, basis):
    return [h for h in range(1, 1 << (2*w))
            if all(not ((h & z).bit_count() & 1) for z in basis)]

def local(A, B, p):
    roots = (0, -A, -B)
    w = 3 if p == 2 else 2
    D = {}
    for r in roots:
        zs = [r-s if r != s else prod(r-t for t in roots if t != r)
              for s in roots[:2]]
        insert(D, lc(zs[0], p) | (lc(zs[1], p) << w))
    def accept(z):
        if 0 not in z:
            a, b, c = (lc(v, p) for v in z)
            if a ^ b ^ c == 0:
                insert(D, a | (b << w))
    if p == 2 and len(D) < w:
        for u in (1, 3, 5, 7):
            accept([u-4*s for s in roots])
    pk = 1
    for k in range(33):
        if len(D) == w:
            break
        for r in roots:
            for u in range(1, 8 if p == 2 else p):
                if u % p:
                    accept([r+u*pk-s for s in roots])
                if len(D) == w:
                    break
            if len(D) == w:
                break
        pk *= p
    assert len(D) == w, (A, B, p, D)
    return w, tuple(sorted(D.values()))

def upper(A, B):
    G = (-1,) + tuple(sorted({2, *primes_of(A), *primes_of(B), *primes_of(B-A)}))
    m = len(G)
    D = {}
    insert(D, 1 | (1 << m))
    for p in G[1:]:
        w, L = local(A, B, p)
        c = [lc(g, p) for g in G]
        cols = c + [v << w for v in c]
        for h in orth(w, L):
            insert(D, sum(((h & v).bit_count() & 1) << j for j,v in enumerate(cols)))
    return 2*m-len(D)-2

def double_x(x, A, B):
    f = x*(x+A)*(x+B)
    return (x*x-A*B)**2/(4*f) if f else None

def torsion_possible(x, A, B):
    # Mazur with full rational 2-torsion: each order divides 8 or 6.
    h = double_x(x, A, B)
    if h is None:
        return True
    k = double_x(h, A, B)
    return k is None or k == h or k in (0,-A,-B)

@lru_cache(None)
def red_order(p, a, b):
    return p+1+sum((0 if z == 0 else 1 if pow(z,(p-1)//2,p)==1 else -1)
                   for x in range(p) for z in [x*(x+a)*(x+b) % p])

T = symbols('T')
def torsion_x(A, B):
    roots = (0, -A, -B)
    xs = set(map(F, roots))
    level = xs.copy()
    for _ in range(2):
        new = set()
        for x in level:
            a,b,c = (sq(x-r) for r in roots)
            if None not in (a,b,c):
                for v in (b,-b):
                    for w in (c,-c):
                        new.add(x+a*v+a*w+v*w)
        level = new-xs
        xs.update(new)
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71):
        if A*B*(B-A) % p and red_order(p,A%p,B%p) % 3:
            break
    else:
        div3 = Poly(3*T**4+4*(A+B)*T**3+6*A*B*T*T-(A*B)**2,T)
        for t in div3.ground_roots():
            x = F(int(t.p),int(t.q))
            if sq(x*(x+A)*(x+B)) is None:
                continue
            xs.add(x)
            for r in roots:
                xs.add(r+F(prod(r-s for s in roots if s!=r),x-r))
    assert 4+2*(len(xs)-3) in (4,8,12,16)
    assert all(sq(x*(x+A)*(x+B)) is not None for x in xs)
    return xs

def slopes(L,i,j,A,B,second):
    u,v = L-2*i,L-2*j
    ts = torsion_x(A,B)
    ans = set()
    for h in ts:
        if h <= 0:
            continue
        if second:
            den = (u*v)**2-4*h
            if den <= 0:
                continue
            X = L*L*h/den
        else:
            X = h
        s = sq(L*L+4*X)
        if s is None:
            continue
        x = (s-L)/2
        if x <= 0:
            continue
        a,b = x.numerator,x.denominator
        if all(isqrt(z := a*(a+b*k))**2 == z for k in (0,i,j,L-j,L-i,L)):
            ans.add(x)
    return ans, 4+2*(len(ts)-3)

assert upper(52,570)==0
print("original finite (X,x) pairs:",
      [(h, sorted({(-53+s)/2,(-53-s)/2})) for h in sorted(torsion_x(52,570))
       for s in [sq(2809+4*h)]], flush=True)

counts, first_bounds, tors_orders = Counter(), Counter(), Counter()
records = []
wins = set()
for L in range(5,57):
    for i in range(1,(L+1)//2):
        for j in range(i+1,(L+1)//2):
            if gcd(gcd(i,j),L) != 1:
                continue
            counts['primitive sextets'] += 1
            A,B = i*(L-i),j*(L-j)
            r = upper(A,B)
            first_bounds[r] += 1
            cand = None
            if r == 0:
                cand, order = slopes(L,i,j,A,B,False)
                tors_orders['first',order] += 1
            u,v = L-2*i,L-2*j
            C,D = A*v*v,B*u*u
            inf = F((u*v)**2,4)
            assert sq(inf*(inf+C)*(inf+D)) is not None
            if not torsion_possible(inf,C,D):
                counts['second positive rank certified at infinity'] += 1
            else:
                r2 = upper(C,D)
                counts['second infinity torsion, upper '+str(r2)] += 1
                if r2 == 0:
                    more, order = slopes(L,i,j,C,D,True)
                    tors_orders['second',order] += 1
                    if cand is not None:
                        assert more == cand
                    cand = more
            if cand is None:
                continue
            records.append([L,i,j,[[x.numerator,x.denominator] for x in sorted(cand)]])
            counts['primitive rank-zero filtered'] += 1
            counts['with sextet slope'] += bool(cand)
            for d in range(1,56//L+1):
                for t in range(57-d*L):
                    counts['translated/dilated copies filtered'] += 1
                    for x in cand:
                        # Integer representative, anchor root d*x.numerator.
                        c,e = d*x.numerator,x.denominator
                        a,q = c*(c-e*t),c*e
                        hit = [n for n in range(57) if (z:=a+q*n)>=0 and isqrt(z)**2==z]
                        if len(hit)>=13:
                            wins.add((a,q,tuple(hit)))
print("counts:", dict(counts))
print("first-curve certified rank upper bound histogram:",sorted(first_bounds.items()))
print("rank-zero torsion orders:",sorted(tors_orders.items()))
print("all finite nonempty positive sextet slope lists:",
      [r for r in records if r[-1]])
print("wins from these lists:", sorted(wins))
with tempfile.NamedTemporaryFile(mode='w',prefix='rudin_sextet_sieve_',suffix='.json',delete=False) as f:
    json.dump(records,f,separators=(',',':'))
    print("normalized sextet records for coverage:",f.name)
```
