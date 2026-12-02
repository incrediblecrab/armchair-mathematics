```python
from math import comb, factorial
from collections import defaultdict

# F=A^{-1}, A_st=(-1)^d [d+1]_x. Compute its bottom row per
# fixed support, summed over all flats on that support of the given type.
# Only coefficients through x^3 are needed for the rank-seven gamma cubic.
def times_bracket(f, length):
    return [sum(f[max(0, k-length+1):k+1]) for k in range(4)]

def support_table(n):
    F = {}
    T = defaultdict(lambda: [0]*4)
    for r in range(7):
        for w in (0, 1):  # transversal or whole-line union
            s = r-w
            if s < 0 or (w and s == 0):
                continue
            for u in range(s+1):
                v = s-u
                f = [int(r == 0), 0, 0, 0]
                for (i,j,h), fp in F.items():
                    d = r-i-j-h
                    if d <= 0 or i > u or j > v or h > w:
                        continue
                    m = comb(u,i)*comb(v,j)
                    if not w:
                        m *= 2**(u-i)*n**(v-j)
                    c = -(-1)**d * m
                    for k, z in enumerate(times_bracket(fp, d+1)):
                        f[k] += c*z
                F[u,v,w] = f
                # Combine the top term in F with the proper terms in FZ:
                # (-x)^d - (-1)^d [d+1]_x = -(-1)^d [d]_x.
                d = 7-r
                for k, z in enumerate(times_bracket(f, d)):
                    T[u,v][k] -= (-1)**d*z
    for h in T.values():
        for k in range(4):
            h[k] -= sum(comb(6-2*j,k-j)*h[j] for j in range(k))
    return T

def gamma(T,a,b):
    g = [0]*4
    for (i,j), v in T.items():
        m = comb(a,i)*comb(b,j)
        for k in range(4):
            g[k] += m*v[k]
    return tuple(g)

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def diff(seq):
    return [v-u for u,v in zip(seq,seq[1:])]

# Convert exact values at z=0,...,m to ordinary power coefficients in z.
def power_coeffs(seq):
    out = [0]*len(seq)
    falling = [1]
    for k in range(len(out)):
        c, rem = divmod(seq[0], factorial(k))
        assert not rem
        for i,v in enumerate(falling):
            out[i] += c*v
        falling = [v-k*w for v,w in zip([0]+falling,falling+[0])]
        seq = diff(seq)
    return tuple(out)

tabs = [support_table(n) for n in range(3,28)]
pairs = [(a,b) for a in range(1,31) for b in range(1,32-a)]
P = {}
for a,b in pairs:
    samples = [gamma(T,a,b) for T in tabs]
    P[a,b] = power_coeffs([disc(g) for g in samples])
    if (a,b) in ((6,1),(1,6),(4,3)):
        print("a,b =", (a,b), "G at n=3:", samples[0], "disc:", disc(samples[0]))
    if (a,b) == (6,1):
        print("G coefficients as polynomials in n-3:",
              [power_coeffs(list(v[:7])) for v in zip(*samples)])
        print("disc coefficients in n-3:", [v for v in P[a,b] if v])

bad_slices = [(a,b) for a,b in pairs if a+b >= 7 and
              (P[a,b][0] <= 0 or min(P[a,b]) < 0)]
print("Fixed pairs with a+b in [7,31]:", sum(a+b >= 7 for a,b in pairs),
      "not certified strictly positive on all real n>=3 by coefficients:", bad_slices[:20])

# Attempt a single certificate for ALL admissible a,b,n. The total degree
# in (a,b) is <=24, since each gamma coefficient uses <=6 support lines.
# Expand in binom(a-A,p) binom(b-B,q) (n-3)^k on the six covering orthants.
def vdiff(row):
    return [tuple(y-x for x,y in zip(u,v)) for u,v in zip(row,row[1:])]

base = [(a,7-a) for a in range(1,7)]
stats = {s:[0,0,0,None] for s in base}
Q = P
for p in range(25):
    for A,B in base:
        row = [Q[A,B+j] for j in range(25-p)]
        for q in range(25-p):
            coeff = row[0]
            st = stats[A,B]
            st[0] += sum(c > 0 for c in coeff)
            st[1] += coeff.count(0)
            st[2] += sum(c < 0 for c in coeff)
            if min(coeff) < 0 and st[3] is None:
                k = next(k for k,c in enumerate(coeff) if c < 0)
                st[3] = (p,q,k,coeff[k])
            row = vdiff(row)
    Q = {(a,b):tuple(y-x for x,y in zip(v,Q[a+1,b]))
         for (a,b),v in Q.items() if (a+1,b) in Q}

for s in base:
    print("base",s,"positive, zero, negative, first negative:",stats[s],
          "constant:",P[s][0])
```
