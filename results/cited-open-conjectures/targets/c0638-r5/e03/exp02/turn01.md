```python
from fractions import Fraction
from math import comb, factorial

sizes = (67, 70, 73, 76)
fact = [factorial(i) for i in range(max(sizes) + 1)]
scale = 10**12
records = []
counts = {}

for n in sizes:
    centers = [k for k in range(1, n + 1)
               if 9*n <= 16*k*k and 4*k*k <= 9*n]
    W = max(centers) + 1
    I, P, shapes = ([0] * (W + 1) for _ in range(3))
    xs = []

    # Build the transposed partition from bottom row to top row.
    # For bottom-up row lengths a_i, xs[i] = a_i+i (zero-based).
    # Adding a top row of length a adds hook product
    # (a+d)! / prod(a+d-y for y in xs), where d=len(xs).
    def row_hooks(a):
        x = a + len(xs)
        omitted = 1
        for y in xs:
            omitted *= x - y
        return fact[x] // omitted

    def visit(rem, least, capacity):
        # capacity = n! divided by the product of hooks in the lower rows.
        j = len(xs) + 1
        f, residue = divmod(capacity, row_hooks(rem))
        assert residue == 0
        shapes[j] += 1
        I[j] += f
        P[j] += f*f
        if j < W:
            for a in range(least, rem//2 + 1):
                child = capacity // row_hooks(a)
                xs.append(a + j - 1)
                visit(rem-a, a, child)
                xs.pop()

    visit(n, 1, fact[n])

    # Independent shape-count check by largest part, and two-column identities.
    ways = [1] + [0]*n
    for j in range(1, W + 1):
        previous = ways[n]
        for s in range(j, n + 1):
            ways[s] += ways[s-j]
        assert shapes[j] == ways[n] - previous
    assert P[1] == I[1] == 1
    assert P[2] == comb(2*n, n)//(n+1) - 1
    assert I[2] == comb(n, n//2) - 1

    counts[n] = (I, P)
    print("n, centers, enumerated shapes:", n, centers, sum(shapes), flush=True)
    for k in centers:
        L, M, U = P[k-1:k+2]
        threshold = Fraction((I[k-1]*I[k+1])**2, I[k]**4)
        R = Fraction(M*M, L*U)
        collision = R * threshold
        gap = M*M - L*U
        assert (collision < threshold) == (gap < 0)
        records.append((collision, n, k, threshold, R, gap))
        if gap <= 0:
            print("NONPOSITIVE: n,k,Pleft,Pcenter,Pright,gap", n,k,L,M,U,gap)

# Fraction ordering compares integer cross-products; floors are for display only.
print("Ranked by collision ratio. Columns: n k floor(10^12*collision) "
      "floor(10^12*threshold) floor(10^12*R)")
for c,n,k,t,r,g in sorted(records):
    print(n, k, int(scale*c), int(scale*t), int(scale*r))
print("centers, collision<1, gap<0, gap=0:",
      len(records), sum(z[0]<1 for z in records),
      sum(z[5]<0 for z in records), sum(z[5]==0 for z in records))
for label, z in (("strongest collision dip", min(records)),
                 ("closest to crossing", min(records, key=lambda z: z[4]))):
    c,n,k,t,r,g = z
    I,P = counts[n]
    print(label, "n,k =", n,k, "I triple =", I[k-1:k+2],
          "P triple =", P[k-1:k+2], "signed gap =", g)
```
