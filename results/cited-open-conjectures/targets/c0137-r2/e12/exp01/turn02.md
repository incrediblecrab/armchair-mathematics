```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import gcd
import numpy as np
import sympy as s

x = s.symbols("x")

# Generate indices from h, with no upper bound imposed on the totient.
H = 189
primes = list(map(int, s.primerange(3, 2*H+2)))
I = {}
def gen(start, u, w, d):
    if u > 1 and 2*w <= H:
        I[u] = (d, 2*w)
    k = 1
    while k*w <= H:
        I[2*k*u] = (k*d, k*w)
        k *= 2
    for i in range(start, len(primes)):
        p = primes[i]
        W = w*((p-1)//2)
        if W > H:
            break
        U, D = u*p, d*(p-1)
        while W <= H:
            gen(i+1, U, W, D)
            U *= p
            D *= p
            W *= p
gen(0, 1, 1, 1)
groups = defaultdict(list)
for n, (d,h) in I.items():
    if d >= 8:
        groups[d].append(n)
pairs = [(d,n,m) for d in sorted(groups)
         for n,m in combinations(sorted(groups[d]), 2)]
assert len(pairs) == 8296
used = sorted({j for _,n,m in pairs for j in (n,m)})
K = max(d for d,n,m in pairs)//2

# First half of Phi_n from the truncated Mobius product; reflection gives the rest.
@cache
def half(n):
    k = I[n][0]//2
    a = [1]+[0]*k
    terms = [(n,1)]
    for p in s.factorint(n):
        terms += [(r//p,-e) for r,e in terms]
    for r,e in terms:
        if e == 1:
            for i in range(k,r-1,-1):
                a[i] -= a[i-r]
        else:
            for i in range(r,k+1):
                a[i] += a[i-r]
    return a
def full(n):
    a = half(n)
    return a+a[-2::-1]
for n in (15,32,40,used[-1]):
    assert full(n) == s.cyclotomic_poly(n,x,polys=True).all_coeffs()

# T_n(t) = w[0] + sum_{j>=1} w[j] L_j(t), L_j(x+1/x)=x^j+x^-j.
weights = {n:half(n)[::-1] for n in used}
allowed = {}
alive = pairs
for p in (3,5):
    mods = np.array(list(product(range(p), repeat=4)), dtype=np.int32)
    seq = np.zeros((K+1,p**4,4), dtype=np.int32)
    seq[0,:,0] = 2
    seq[1,:,1] = 1
    for j in range(2,K+1):
        v = seq[j-1]
        z = np.roll(v,1,axis=1)
        z[:,0] = 0
        seq[j] = (z-v[:,3:4]*mods[:,::-1]-seq[j-2]) % p
    seq[0,:,0] = 1
    seq = seq.reshape(K+1,-1)
    base = np.array([1,p,p**2,p**3],dtype=np.int32)
    pos, neg = {}, {}
    for n in sorted({i for _,a,b in alive for i in (a,b)}):
        w = weights[n]
        assert sum(map(abs,w))*(p-1) < 2**31
        z = ((np.asarray(w,dtype=np.int32) @ seq[:len(w)]) % p).reshape(-1,4)
        pos[n], neg[n] = z @ base, ((-z)%p) @ base
    keep = {}
    for key in alive:
        d,n,m = key
        a = np.flatnonzero(pos[n] == neg[m])
        if len(a):
            keep[key] = frozenset(map(int,a))
    allowed[p] = keep
    alive = list(keep)
    print("mod",p,"surviving pairs:",len(alive),
          "of which D>=16:",sum(d>=16 for d,n,m in alive),flush=True)

# Exact reconstruction by interpolation, avoiding Hensel branching at repeated
# modular factors. If T(k)=0, use its FIRST NONZERO Taylor coefficient at k:
# any irreducible quartic divisor g has g(k)!=0, so g(k) divides that coefficient.
@cache
def jet(k,r):
    a = [2 if r==0 else 0, k if r==0 else int(r==1)]
    lower = jet(k,r-1) if r else None
    for j in range(2,K+1):
        a.append(k*a[-1]-a[-2]+(lower[j-1] if r else 0))
    return a
@cache
def value(n,k,r):
    w = weights[n]
    a = jet(k,r)
    return sum(i*j for i,j in zip(w,a)) - (w[0] if r==0 else 0)
orders = Counter()
def first(n,m,k):
    for r in range(I[n][0]//2+1):
        v = value(n,k,r)+value(m,k,r)
        if v:
            orders[r] += 1
            return abs(v)
    raise ArithmeticError("zero trace polynomial")
@cache
def divs(v):
    return tuple(map(int,s.divisors(v)))
@cache
def signed(v):
    return tuple(z for i in divs(v) for z in (i,-i))
def divides(S,f):
    w = S.copy()
    for i in range(len(w)-8):
        if w[i]:
            a,r = divmod(w[i],f[0])
            if r:
                return False
            for j in range(1,9):
                w[i+j] -= a*f[j]
    return not any(w[-8:])
@cache
def classify(f):
    F = s.Poly.from_list(f,gens=x,domain=s.ZZ)
    return F.is_irreducible and not F.is_cyclotomic

stats = Counter()
hits = []
for key in alive:
    d,n,m = key
    plus,minus,zero,one,negone = [first(n,m,k) for k in (2,-2,0,1,-1)]
    S = None
    for A in (1,2):
        # Also test leading coefficient 2 in the larger h window as a cross-check.
        for u,v in product(divs(plus),divs(minus)):
            # u=g(2)=f(1)>0, v=g(-2)=f(-1)>0.
            if (u-v)%4:
                continue
            delta, avg = (u-v)//4, (u+v)//2
            for F in signed(zero):
                C,r = divmod(avg-F-16*A,4)
                if r:
                    continue
                for y in signed(one):
                    ym = 2*(A+C+F)-y
                    if ym==0 or negone%ym:
                        continue
                    B,r = divmod(A+C+F+delta-y,3)
                    E = delta-4*B
                    if r or gcd(A,B,C,E,F)!=1:
                        continue
                    stats["primitive interpolants"] += 1
                    for p in (3,5):
                        inv = pow(A,-1,p)
                        idx = 0
                        for z in (B,C,E,F):
                            idx = p*idx + (inv*z)%p
                        if idx not in allowed[p][key]:
                            break
                    else:
                        stats["exact octic divisions"] += 1
                        f = (A,B,4*A+C,3*B+E,6*A+2*C+F,3*B+E,4*A+C,B,A)
                        if S is None:
                            S = [a+b for a,b in zip(full(n),full(m))]
                        if not divides(S,f):
                            continue
                        stats["exact divisions with zero remainder"] += 1
                        if not classify(f):
                            continue
                        P = s.Poly.from_list(S,gens=x,domain=s.ZZ)
                        O = s.Poly.from_list(f,gens=x,domain=s.ZZ)
                        Q = P.exquo(O)  # Remove precisely one copy, not all copies.
                        scalar,factors = Q.factor_list()
                        cyclo = []
                        for L,e in factors:
                            if L.is_cyclotomic:
                                Q = Q.exquo(L**e)
                                cyclo.append((tuple(map(int,L.all_coeffs())),int(e)))
                        assert P == O*Q*s.prod(s.Poly.from_list(c,gens=x,domain=s.ZZ)**e
                                              for c,e in cyclo)
                        hits.append((d,n,m,f[:5],str(Q.as_expr()),cyclo))
                        if Q.degree()>0:
                            print("COUNTEREXAMPLE:",key,P.factor_list(),flush=True)
print("Reconstruction:",dict(stats),"first nonzero Taylor orders:",dict(orders))
print("All hits (D,n,m,leading half of octic,stripped cofactor,cyclotomic factors):")
for row in hits:
    print(row)
print("Total octic hits:",len(hits),"positive-degree stripped cofactors:",
      sum(s.degree(s.sympify(row[4]),x)>0 for row in hits))
```
