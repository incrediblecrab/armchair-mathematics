```python
from functools import cache
from math import prod
from fractions import Fraction
from sympy import primerange

@cache
def flag_weights(r):
    full = (1 << (r-1)) - 1
    weights = [[0] * (full+1) for _ in range((r-1)//2+1)]
    for S in range(1 << (r-2)):
        if S & (S << 1):
            continue
        D = full ^ S
        T = D
        while True:
            weights[S.bit_count()][T] += (-1)**(D.bit_count()-T.bit_count())
            if not T:
                break
            T = (T-1) & D
    return weights

@cache
def brow(q, n):
    b = [1]
    for j in range(1, min(n, 6)+1):
        a, rem = divmod(b[-1]*(q**(n-j+1)-1), q**j-1)
        assert not rem
        b.append(a)
    return b + [0]*(7-len(b))

def flag_matrix(q, n, r):
    weights = flag_weights(r)
    mat = [[w[0]] + [0]*(r-1) for w in weights]
    for T in range(1, 1 << (r-1)):
        ranks = [j for j in range(1, r) if T & (1 << (j-1))]
        extensions = prod(brow(q, n-i)[j-i] for i,j in zip(ranks, ranks[1:]))
        for row, w in zip(mat, weights):
            row[ranks[0]] += w[T]*extensions
    return mat

def apply(mat, w):
    return tuple(sum(a*b for a,b in zip(row,w)) for row in mat)

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def plus(g, h, k):
    return tuple(a+k*b for a,b in zip(g,h))

primes = list(primerange(2, 128)) + [251, 257]
qs = sorted(set(primes) | {p**k for p in primes for k in range(2,8) if p**k <= 128})
best, counts, covered = {}, {}, {}
def check(family, r, q, n, param, g):
    D = disc(g)
    assert min(g) > 0, (family,r,q,n,param,g)
    if D < 0:
        print("COUNTEREXAMPLE candidate:", family, "r,q,n,parameter =", (r,q,n,param),
              "G ascending =", g, "discriminant =", D, flush=True)
        raise SystemExit
    key = family,r
    counts[key] = counts.get(key,0)+1
    scale = g[1]**2 if r==6 else (g[1]*g[2])**2
    old = best.get(key)
    if old is None or D*old[1] < old[0]*scale:
        best[key] = D,scale,(q,n,param),g
    if q==2 and n==r and ((family=="flat" and param==n-1) or (family=="pencil" and param==2)):
        print("reference", key, (q,n,param), "G =",g,"disc =",D, flush=True)

for q in qs:
    for r in (6,7):
        for n in list(range(r,r+21)) + [r+32,r+64]:
            mat = flag_matrix(q,n,r)
            B = brow(q,n)
            for d in range(n):
                b = brow(q,d)
                g = apply(mat, [1]+[B[j]-b[j] for j in range(1,r)])
                check("flat",r,q,n,d,g)
            if q not in primes:
                continue
            h,u = brow(q,n-1),brow(q,n-2)
            g2 = apply(mat,[1]+[B[j]-(q-1)*h[j]+(q-2)*u[j] for j in range(1,r)])
            slope = apply(mat,[0]+[h[j]-u[j] for j in range(1,r)])
            max_t = q-1  # t=m-2
            if r==6:
                C,D1,D2 = (disc(plus(g2,slope,t)) for t in (0,1,2))
                A = (D2-2*D1+C)//2
                L = D1-C-A
                tests = {0,max_t}
                if A>0:
                    lo = (-L)//(2*A)
                    tests.update(t for t in (lo,lo+1) if 0<=t<=max_t)
            else:
                tests = range(max_t+1)
            covered[r] = covered.get(r,0)+q
            for t in tests:
                check("pencil",r,q,n,t+2,plus(g2,slope,t))

print("q values:",qs)
print("exact evaluations:",counts,"pencil parameter tuples certified:",covered)
for key,(D,scale,params,g) in sorted(best.items()):
    f = Fraction(D,scale)
    print("minimum scaled discriminant among evaluated cases:",key,"(q,n,param) =",params,
          "exact sign =", (D>0)-(D<0), "ratio approx =",float(f))
    if max(map(int.bit_length,g)) < 300:
        print("  G =",g,"disc =",D,"exact ratio =",f)
```
