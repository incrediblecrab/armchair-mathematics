```python
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod

# C_N = [x^5 a^(5N+11) b^4] det[P_(N+i+j)].
# Test the finite prefix directly, then try to certify the entire tail.
N0, HBASE = 128, 5
one = (1, 0, 0, 0, 0)

def mul(a, b):
    return tuple(sum(a[j] * b[k-j] for j in range(k+1)) for k in range(5))

def linear_factors(pairs):
    a = [1, 0, 0, 0, 0]
    for c, d in pairs:
        for k in range(4, 0, -1):
            a[k] = c*a[k] + d*a[k-1]
        a[0] *= c
    return tuple(a)

def direct(n, entries):
    dp = {0: one}
    for mask in range(1, 32):
        i = mask.bit_count() - 1
        acc = [0]*5
        for j in range(5):
            if mask & (1 << j):
                sign = (-1)**((mask >> (j+1)).bit_count())
                term = mul(dp[mask ^ (1 << j)], entries[n+i+j])
                for k, v in enumerate(term):
                    acc[k] += sign*v
        dp[mask] = tuple(acc)
    return dp[31]

entries = {n: linear_factors((h, n-h) for h in range(1, n))
           for n in range(1, N0+9)}
C = {}
for n in range(1, N0+1):
    det = direct(n, entries)
    assert det[0] == prod(factorial(j)*factorial(n+j-1) for j in range(5))
    C[n] = det[4]
print("Direct prefix:", len(C), "positive:", sum(v > 0 for v in C.values()),
      "zero:", sum(v == 0 for v in C.values()))
print("First three exact C_N:", [C[n] for n in (1, 2, 3)])
if any(v < 0 for v in C.values()):
    n = next(n for n, v in C.items() if v < 0)
    print("COUNTEREXAMPLE:", n, (5, 5*n+11, 4), C[n])
    raise SystemExit

patterns = {}
for p in permutations(range(5)):
    s = tuple(sorted(i+p[i] for i in range(5)))
    sign = (-1)**sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5))
    patterns[s] = patterns.get(s, 0) + sign

def edge_data(n):
    edges = [linear_factors((n+l, s-l) for l in range(s)) for s in range(9)]
    rows = []
    for shifts, sign in patterns.items():
        if not sign:
            continue
        w = one
        for s in shifts:
            w = mul(w, edges[s])
        powers = tuple(sum((n+s)**j for s in shifts) for j in range(1, 5))
        rows.append((tuple(sign*v for v in w), powers))
    return rows

# F = 24 C_N / ((N-1)!)^5 at H_j = sum_{h<N} h^(-j).
# Split each entry at h=N. Its bulk factors, after removing (N-1)!,
# are 1+((N+s)/h-1)w. Newton's identities give their product through w^4.
def F(n, data, h1, h2, h3, h4):
    total = 0
    d = 5*(n-1)
    for (w0,w1,w2,w3,w4), (s1,s2,s3,s4) in data:
        a, b, c, e = s1*h1, s2*h2, s3*h3, s4*h4
        p = a-d
        q = b-2*a+d
        r = c-3*b+3*a-d
        t = e-4*c+6*b-4*a+d
        total += (w0*(p**4-6*p*p*q+3*q*q+8*p*r-6*t)
                  + 4*w1*(p**3-3*p*q+2*r)
                  + 12*w2*(p*p-q) + 24*w3*p + 24*w4)
    return total

def harmonics(n):
    return tuple(sum((Fraction(1, h**j) for h in range(1, n)), Fraction())
                 for j in range(1, 5))

for n in (1, 3, 10, 32, N0):
    assert F(n, edge_data(n), *harmonics(n))*factorial(n-1)**5 == 24*C[n]
assert harmonics(N0)[0] >= HBASE
# For N>=N0, H1>=HBASE and 1<=H4<=H3<=H2<2 by telescoping 1/(h(h-1)).

def differences(vals):
    out = []
    while vals:
        out.append(vals[0])
        vals = [b-a for a, b in zip(vals, vals[1:])]
    return out

def taylor4(vals):
    a,b,c,d,e = differences(vals)
    # 24 times the ordinary coefficients about HBASE, from five integer samples.
    return (24*a, 24*b-12*c+8*d-6*e, 12*c-12*d+11*e, 4*d-6*e, e)

# F has degrees <= (24,4,2,1,1) in (N,H1,H2,H3,H4):
# the edge product has 20 factors, and the bulk Newton term has weight <=4.
# Use binom(N-N0,k), powers of H1-HBASE, and Bernstein bases on [1,2]
# in the last three coordinates. Each basis function is nonnegative.
grid = {}
for n in range(N0, N0+25):
    data = edge_data(n)
    for h3, h4 in product((1, 2), repeat=2):
        vals = [taylor4([F(n, data, HBASE+i, h2, h3, h4) for i in range(5)])
                for h2 in (1, 2, 3)]
        for j, (a,b,c) in enumerate(zip(*vals)):
            # Four times the quadratic Bernstein ordinates on [1,2].
            for k, v in enumerate((4*a, a+4*b-c, 4*b)):
                grid.setdefault((j,k,h3-1,h4-1), []).append(v)

cert = {(i,)+key: v for key, vals in grid.items()
        for i, v in enumerate(differences(vals))}
neg = [(key,v) for key,v in cert.items() if v < 0]
pos = [(key,v) for key,v in cert.items() if v > 0]
corners = [cert[0,0,k,l,m] for k,l,m in product(range(3),range(2),range(2))]
print("Tail certificate (scaled by 96):", len(pos), "positive,",
      len(cert)-len(pos)-len(neg), "zero,", len(neg), "negative")
print("Smallest constant Bernstein ordinate:", min(corners))
print("Exact degree in N:", max(key[0] for key,v in cert.items() if v))
print("[N^14 H1^4]F, across Bernstein ordinates:",
      sorted({Fraction(cert[14,4,k,l,m], 96*factorial(14))
              for k,l,m in product(range(3),range(2),range(2))}))
if neg:
    print("First failed basis coordinate (not a counterexample):", neg[0])
else:
    print("Strictly positive for every N>=1:", min(C.values()) > 0 and min(corners) > 0)
```
