```python
from fractions import Fraction
from itertools import groupby
from math import prod
from collections import Counter

N = 16

def partitions(n, top):
    if n == 0:
        yield ()
    for k in range(min(n, top), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

P = [list(partitions(n, n)) for n in range(N+1)]

# The proposed generic Cauchy matrix, after dividing column i by c'_i,
# is exactly the matrix (5.2) with the two Macdonald parameters exchanged.
# Consequently (5.1), with exchanged parameters, gives its cancelled inverse.
def inverse_weight(n, b, j, q, t):
    a = n-b
    w = 1
    for i in range(1, a+1):
        for c in range(1, 2+int(i <= b)):
            if i <= j:
                arm = int(c == 1 and i <= b)
                leg = (a if c == 1 else b)-i
                w *= 1-t**arm*q**(leg+1)
            elif (i,c) == (j+1,1):
                w *= 1-q**(n-2*j)
            else:
                w *= t**(c-1)-q**(i-j-1)
    return w

def cprime(n, b, q, t):
    a = n-b
    return (prod(1-q**(a-c+1)*t**int(c<=b) for c in range(1,a+1))
            *prod(1-q**r for r in range(1,b+1)))

for q,t in ((2,3),(3,5)):
    B = [Fraction(1)]
    for r in range(1,N+1):
        B.append(B[-1]*Fraction(1-t*q**(r-1),1-q**r))
    for n in range(12,N+1):
        for b in range(n//2+1):
            W = [inverse_weight(n,b,j,q,t) for j in range(b+1)]
            for i in range(b+1):
                v = sum(W[j]*B[n-i-j]*B[j-i]/B[n-2*i] for j in range(i,b+1))
                assert v == (cprime(n,b,q,t) if i == b else 0)
print("Cancelled inverse times proposed Cauchy matrix equals diag(c') at both generic test points.", flush=True)

# Pack nonnegative-coefficient polynomials at q=2^bits. The absolute
# coefficient sum is bounded by (N+1)*(2*N)^(2*N): at most (2*d)^n
# fillings in a Schur specialization, and n factors of width <=2*N.
bits = 8*((((N+1)*(2*N)**(2*N)).bit_length()+8)//8)
base = 1 << bits
mask = base-1
br = [(base**r-1)//(base-1) for r in range(2*N+1)]

def vertical_predecessors(shape):
    groups = [(v,len(list(g))) for v,g in groupby(shape)]
    def walk(i, s, k):
        if i == len(groups):
            if k:
                yield s,k
            return
        v,m = groups[i]
        for h in range(m+1):
            yield from walk(i+1,s+(v,)*(m-h)+((v-1,)*h if v>1 else ()),k+h)
    return list(walk(0,(),0))

shapes = [s for layer in P for s in layer]
pred = {s:vertical_predecessors(s) for s in shapes}
S = {s:[0]*(min(sum(s),N//2)+1) for s in shapes}
S[()][0] = 1

def add_letter(old, r, vdegree):
    # Schur branching on lambda': removing a horizontal strip there
    # means removing a vertical strip from lambda.
    out = {s:terms.copy() for s,terms in old.items()}
    for s,target in out.items():
        for beta,k in pred[s]:
            src = old[beta]
            off = k*vdegree
            for j in range(min(len(src),len(target)-off)):
                if src[j]:
                    target[j+off] += src[j] << (bits*r*k)
    return out

def weights(n,b,d):
    a = n-b
    out = []
    for p in range(b+1):
        # If p>a-d, the lower cells include [0]; no singular division.
        if p > a-d:
            out.append(0)
            continue
        w = base**(d*p)
        w *= prod(br[a-i+1-d]*br[b-i+1] for i in range(1,p+1))
        if a>p:
            w *= br[n-2*p]*prod(br[i-p-1] for i in range(p+2,a+1))
        w *= prod(br[d+i-p-1] for i in range(p+1,b+1))
        out.append(w)
    return out

counts = {n:Counter() for n in range(12,N+1)}
bench = {}
for d in range(1,N-3):
    S = add_letter(add_letter(S,d-1,0),d-1,1)
    for n in counts:
        for b in range(3,n//2+1):
            a = n-b
            if d >= a:
                continue
            W = weights(n,b,d)
            m = max((a+d-1)//d,1+(b+d-1)//d)
            for lam in P[n]:
                if not m <= len(lam) <= n-5:
                    continue
                z = sum(w*f for w,f in zip(W,S[lam]))
                counts[n]["tested"] += 1
                if not z:
                    counts[n]["zero"] += 1
                    continue
                coeff = []
                while z:
                    digit = z & mask
                    if digit >= base//2:
                        digit -= base
                    coeff.append(digit)
                    z = (z-digit) >> bits
                    if digit < 0:
                        raise ArithmeticError(("negative",a,b,lam,d,len(coeff)-1-d*(n+b),digit))
                lo = next(i for i,c in enumerate(coeff) if c)
                assert lo+len(coeff)-1 == d*(n+b)+a*(a-1)//2+b*(b-1)//2-n
                assert coeff[lo:] == coeff[lo:][::-1]
                counts[n]["nonzero"] += 1
                counts[n]["positive_scalar_coefficients"] += sum(c>0 for c in coeff)
                if (a,b,lam,d) in ((7,5,(2,2,2,2,2,1,1),1),(7,5,(3,3,3,3),2)):
                    bench[(a,b,lam,d)] = (lo,len(coeff)-1,coeff[lo:lo+6],max(coeff),sum(coeff))
for n,stats in counts.items():
    print(n,dict(stats))
print("Benchmarks: shifted lowest/highest degrees, first six coefficients, maximum, sum:",bench)
```
