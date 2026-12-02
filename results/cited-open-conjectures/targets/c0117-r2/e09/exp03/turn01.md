```python
from math import comb, factorial

base, cap = 128, 62
N = base + 2*(cap+2) + 2
end = base + 4*cap + 6

# U[k][t] counts permutations of size t and width at most k.
# Solve the scaled Toda coefficient identity for U[k][s+1].
fac = [factorial(t) for t in range(N+1)]
U = [[fac[t] if t <= k else 0 for t in range(N+1)] for k in range(N+1)]
for s in range(1, N):
    c = [comb(s, i) for i in range(s+1)]
    L = [x*x for x in c]
    R = [0] + [c[i]*(c[i]-c[i-1]) for i in range(1, s+1)]
    for k in range(1, s+1):
        up, here, down = U[k+1], U[k], U[k-1]
        here[s+1] = (sum(L[i]*up[i]*down[s-i] for i in range(s+1))
                     - sum(R[i]*here[i]*here[s+1-i] for i in range(1, s+1)))
for s in range(1, N+1):
    assert U[1][s] == 1 and U[2][s] == comb(2*s, s)//(s+1)
    assert all(U[k][s] > U[k-1][s] for k in range(1, s+1))
assert [U[k][8]-U[k-1][8] for k in range(1, 9)] == [1,1429,14337,17557,6105,841,49,1]

def diff(z):
    return [v-u for u, v in zip(z, z[1:])]

# Stable hook polynomials b_a have degree <= 2a for s >= 2a.
# Recover each from exact consecutive rows; verify all unused rows through N.
B = []
for a in range(cap+3):
    actual = [U[s-a][s]-U[s-a-1][s] if s > a else 0 for s in range(N+1)]
    last = base + 2*a
    z = actual[base:last+1]
    edges = []
    while z:
        edges.append(z[-1])
        z = diff(z)
    col = actual[:last+1]
    for s in range(last+1, end+1):
        for i in range(len(edges)-2, -1, -1):
            edges[i] += edges[i+1]
        col.append(edges[0])
        if s <= N:
            assert col[s] == actual[s], (a, s)
    B.append(col)

def E(a, s):
    return B[a+1][s+1] - B[a+1][s]

def numerator(kind, a, s):
    if kind == "size":    # h_{s+1}(k) - h_s(k), k=s-a
        return E(a+1,s+1)*B[a][s] - E(a,s)*B[a+1][s+1]
    if kind == "width":   # h_s(k+1) - h_s(k)
        return E(a-1,s)*B[a][s] - E(a,s)*B[a-1][s]
    return B[a][s]*B[a][s+1] - B[a-1][s]*B[a+1][s+1]

def signindex(v):
    return 0 if v < 0 else 1 if v == 0 else 2

for kind in ("size", "width", "odds"):
    start = int(kind != "size")
    prefix = [0, 0, 0]
    newton = [0, 0, 0]
    bad, least, examples = [], None, []
    for a in range(start, cap+1):
        for s in range(a+1, base):
            x = numerator(kind, a, s)
            prefix[signindex(x)] += 1
            if x < 0:
                bad.append(("prefix", a, s))
        bound = 4*a+3
        z = [numerator(kind, a, base+t) for t in range(bound+2)]
        degree = -1
        for j in range(bound+1):
            x = z[0]
            newton[signindex(x)] += 1
            if x < 0:
                bad.append(("Newton", a, j))
            if x:
                degree = j
            if x > 0 and (least is None or x < least[0]):
                least = (x, a, j)
            z = diff(z)
        assert z == [0], (kind, a, z)
        if a in (start, 32, 62):
            examples.append((a, degree))
    print(kind, "prefix(-,0,+)", prefix, "Newton(-,0,+)", newton,
          "least positive (value,a,order)", least, "degrees", examples,
          "negative locations", bad[:20], flush=True)

for r in (33, 63):
    m = n = 129
    A = sum(B[a][m-1]*B[r-a][n+1] for a in range(r+1))
    C = sum(B[a][m]*B[r-a][n] for a in range(r+1))
    print("full convolution (m,n,d), A-B:", (m, n, m+n-r), A-C)
```
