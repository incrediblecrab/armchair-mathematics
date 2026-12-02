```python
from itertools import combinations, permutations
from math import factorial, gcd
from functools import reduce

# Flag counts at m=3 and 4 determine their affine dependence on m.
def gammas(q):
    C = [[1]]
    for n in range(1, 8):
        C.append([1] + [C[n-1][k-1] + q**k*C[n-1][k]
                         for k in range(1, n)] + [1])
    paths = [[(0, 0, 1, 1)]]
    f, h = [1], [1]
    for mask in range(1, 256):
        r = mask.bit_length()
        prev = paths[mask ^ (1 << (r-1))]
        row = []
        for b in range(3):
            a = r-b
            if not 0 <= a <= 7:
                continue
            c = d = 0
            for A, B, v, w in prev:
                if A <= a and B <= b:
                    z = C[7-A][a-A]
                    enter = B == 0 and b == 1
                    c += v*z*(3 if enter else 1)
                    d += w*z*(4 if enter else 1)
            row.append((a, b, c, d))
        paths.append(row)
        f.append(sum(x[2] for x in row))
        h.append(sum(x[3] for x in row))
    for arr in (f, h):
        for j in range(8):
            for mask in range(256):
                if mask & (1 << j):
                    arr[mask] -= arr[mask ^ (1 << j)]
    stable = [s for s in range(128) if not (s & (s << 1))]
    ans = [[sum(arr[255 ^ s] for s in stable if s.bit_count() == k)
            for k in range(5)] for arr in (f, h)]
    assert [a[0] for a in ans] == [2*q**21, 3*q**21]
    return ans

def bez(g):
    d = [(i+1)*g[i+1] for i in range(4)] + [0]
    B = [[0]*4 for _ in range(4)]
    for i in range(1, 5):
        for j in range(i):
            z = g[i]*d[j] - g[j]*d[i]
            for t in range(i-j):
                B[i-1-t][j+t] += z
    assert all(B[i][j] == B[j][i] for i in range(4) for j in range(4))
    return B

subs = [I for k in range(1, 5) for I in combinations(range(4), k)]
terms = {I: [(p, (-1)**sum(a > b for a,b in combinations(p, 2)))
             for p in permutations(I)] for I in subs}

def minor(B, I):
    z = 0
    for p, sign in terms[I]:
        for i,j in zip(I, p):
            sign *= B[i][j]
        z += sign
    return z

# Interpolate an integer-coefficient polynomial from values at 0,...,d.
# Return ordinary power coefficients, not coefficients in a binomial basis.
def power(vals):
    v = list(vals)
    a = []
    while v:
        t, rem = divmod(v[0], factorial(len(a)))
        assert rem == 0
        a.append(t)
        v = [y-x for x,y in zip(v, v[1:])]
    p = []
    for k in reversed(range(len(a))):
        new = [a[k]] + [0]*len(p)
        for j,c in enumerate(p):
            new[j] -= k*c
            new[j+1] += c
        p = new
    return p

# Every flag count has q-degree <= binom(7,2)=21: its Gaussian
# multinomial counts inversions across blocks of seven coordinates.
# A k-row minor thus has bidegree at most (42k,2k) in (q,m).
data = {I: [[] for _ in range(2*len(I)+1)] for I in subs}
sample_negative = None
for q in range(2, 171):
    g3,g4 = gammas(q)
    if q == 2:
        print("q=2: G at m=3, then slope (ascending powers):",
              g3, [b-a for a,b in zip(g3,g4)], flush=True)
        print("q=2,m=3: primitive G:", [a//reduce(gcd,g3) for a in g3],
              flush=True)
    Bs = [bez([a+n*(b-a) for a,b in zip(g3,g4)]) for n in range(9)]
    for I in subs:
        k = len(I)
        if q-2 > 42*k:
            continue
        vals = [minor(B,I) for B in Bs[:2*k+1]]
        if min(vals) < 0 and sample_negative is None:
            n = next(i for i,v in enumerate(vals) if v < 0)
            sample_negative = (q,3+n,I,vals[n])
        for col,v in zip(data[I], power(vals)):
            col.append(v)

print("negative minor at interpolation samples:", sample_negative)
print("I : (#positive,#zero,#negative) in powers of (q-2,m-3); constant positive?")
for I in subs:
    cols = [power(col) for col in data[I]]
    coeff = [c for col in cols for c in col]
    print(I, (sum(c>0 for c in coeff), coeff.count(0), sum(c<0 for c in coeff)),
          cols[0][0] > 0)
    if min(coeff) < 0:
        print(" first negative exponent pairs (q-2,m-3):",
              [(i,j) for j,col in enumerate(cols) for i,c in enumerate(col)
               if c < 0][:6])
```
