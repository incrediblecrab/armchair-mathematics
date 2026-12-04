```python
from math import comb, isqrt

def support(N, ds):
    left = {k for d in ds for k in (d-1, d)}
    return left | {N-1-k for k in left}

def block_sums(N, ds):
    s1 = s3 = 0
    for d in ds:
        z = (N-2*d)**2
        w = (-1)**d * comb(N, d)
        s1 += w*(z-N)
        s3 += w*(z*z-3*(N-1)*z-N)
    return s1, s3

def raw_certificate(N, ds):
    n = N-1
    terms = [(k, (-1)**k * comb(n, k)) for k in support(N, ds)]
    return [sum(w*k**j for k, w in terms) for j in range(5)]

qr64 = {i*i % 64 for i in range(64)}
qr63 = {i*i % 63 for i in range(63)}

def search(N, counts, examples):
    hits = set()
    H = 2*N*(N-1)
    for a in range(1, N//2-4):
        b = a+4
        counts[0] += 1
        # The two signed binomial weights are proportional to U,V.
        s = (a+1)*(a+4)
        U = s*(s+2)
        h = N-a
        s = h*(h-3)
        V = s*(s+2)
        x, y = (N-2*a)**2-N, (N-2*b)**2-N
        A = U*x + V*y
        B = U*(x*x-H) + V*(y*y-H)
        # With Y=z-N, P3(z)=Y^2+(3-N)Y-H.
        # The eliminant is A*Y^2-B*Y-H*A.
        if A == 0:
            counts[1] += 1
            if B == 0:
                counts[2] += 1
                continue  # No single block has both P1=P3=0.
            roots = (0,)
        else:
            D = B*B + 4*H*A*A
            if (D & 63) not in qr64 or D % 63 not in qr63:
                continue
            r = isqrt(D)
            if r*r != D:
                continue
            counts[3] += 1
            den = 2*A
            roots = (num//den for num in (B+r, B-r) if num % den == 0)
        for Y in roots:
            counts[4] += 1
            z = Y+N
            if not 4 <= z <= (N-2)**2:
                continue
            u = isqrt(z)
            if u*u != z or u % 2:
                continue
            d = (N-u)//2
            if min(abs(a-d), abs(b-d)) < 2:
                continue
            counts[5] += 1
            ds = tuple(sorted((a, b, d)))
            S1, S3 = block_sums(N, ds)
            if len(examples) < 6:
                examples.append((N-1, ds, S1 == 0, S3 == 0))
            if S1 == S3 == 0:
                hits.add(ds)
    return hits

# Independent check of the elimination, including a positive control.
# At N=12, (1,3,5) covers the whole grid and must NOT count as a counterexample.
for N in range(12, 45, 2):
    brute = set()
    for a in range(1, N//2-4):
        for d in range(1, N//2):
            if min(abs(a-d), abs(a+4-d)) >= 2:
                ds = tuple(sorted((a, a+4, d)))
                if block_sums(N, ds) == (0, 0):
                    brute.add(ds)
    assert search(N, [0]*6, []) == brute
    if N == 12:
        assert brute == {(1, 3, 5)} and raw_certificate(N, (1, 3, 5)) == [0]*5
print("Small-grid comparison and constant-profile positive control passed.", flush=True)

counts, examples, nhits = [0]*6, [], 0
for t in range(137, 1025):
    N = 60*t+28
    for ds in sorted(search(N, counts, examples)):
        assert len(support(N, ds)) == 12 < N
        cert = raw_certificate(N, ds)
        assert cert == [0]*5
        print("COUNTEREXAMPLE n, endpoints, raw m0..m4:", N-1, ds, cert, flush=True)
        nhits += 1
print("Inclusive t range:", (137, 1024), "n range:", (60*137+27, 60*1024+27))
print("Counts [fixed pairs, A=0, A=B=0, square discriminants with A!=0,"
      " integral Y roots, admissible third endpoints]:", counts)
print("First admissible completions (n, endpoints, S1=0, S3=0):", examples)
print("Distinct certified nonconstant profiles:", nhits)
```
