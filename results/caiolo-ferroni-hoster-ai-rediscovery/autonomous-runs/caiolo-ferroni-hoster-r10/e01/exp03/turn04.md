```python
from math import comb, factorial
from time import monotonic

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

# Direct check of Definitions 2.4, 2.8 and 3.1, grouped by block count.
# S[l][k] counts coarsenings of an l-block partition to k blocks.
S = [[1]]
direct = [None, [1]]

def definition_check(n, c):
    S.append([0] + [S[-1][k-1] + k*S[-1][k] for k in range(1, n)] + [1])
    h = [0]*(n-1)
    for k in range(1, n):
        running = 0
        for i in range(n-k+1):
            running += (-1)**(n-k+i) * int(c[n-i]) * S[n-i][k]
            if i < n-k:
                for j, a in enumerate(direct[k]):
                    h[i+j] -= running*a
        assert running == 0  # exact division of the kernel entry by x-1
    direct.append(h)
    return h

# u encodes y=(1+frac(u/2^20))*2^floor(u/2^20); evaluate G(-y).
scale = 1 << 20
def sign_at(g, u):
    e, m = divmod(u, scale)
    p = scale+m
    z = (p & -p).bit_length()-1
    e += z-20
    p = (p >> z) << max(e, 0)
    s = max(-e, 0)
    if s and p <= 1 << s:
        # Each rounded Horner step adds <1 absolute error; y <= 1.
        h = g[-1]
        for j in range(len(g)-2, -1, -1):
            h = g[j] - ((p*h) >> s)
        if abs(h) > len(g)-1:
            return 1 if h > 0 else -1
    h, shift = g[-1], 0
    for j in range(len(g)-2, -1, -1):
        shift += s
        h = (g[j] << shift) - p*h
    return (h > 0) - (h < 0)

def witnesses(g, prev, pts):
    d = len(g)-1
    exps = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    low, high = (min(exps)-2)*scale, (max(exps)+2)*scale
    if pts:
        low, high = min(low,pts[0]), max(high,pts[-1])
    assert sign_at(g,low) == 1 and sign_at(g,high) == (-1)**d
    out = [low]
    for j in range(1,d):
        lo, hi = pts[j-1:j+1]
        want = (-1)**j
        while hi-lo > 1:
            mid = (lo+hi)//2
            if sign_at(g,mid) == want:
                out.append(mid)
                break
            v = sign_at(prev,mid)
            if not v:
                return None
            if v == want:
                hi = mid
            else:
                lo = mid
        else:
            return None
    out.append(high)
    assert len(out) == d+1 and all(a<b for a,b in zip(out,out[1:]))
    return out

start = monotonic()
A, c, rows = [None,[Z(1)]], [Z(0),Z(1)], []
pts = prev = None
last = 0
for n in range(2, 801):
    D, d = n-2, (n-2)//2
    c = [Z(0)]+[c[k-1]+(n-1)*c[k] for k in range(1,n)]+[Z(1)]
    # B=sum_{k<n} c(n,k)A_k. Each A_k is symmetric about (k-1)/2,
    # since every J_gap is symmetric about gap/2. Hence the given
    # recurrence simplifies to (1-x)H_n=B-x^(n-1)B(1/x), A_n=H_n-B.
    b = [Z(0)]*n
    b[0] = c[1]
    for k in range(3,n):
        ck, ak = c[k], A[k]
        for j in range(1,k//2):
            w = ck*ak[j]
            b[j] += w
            b[k-1-j] += w
        if k % 2:
            b[k//2] += ck*ak[k//2]
    h, v = [], Z(0)
    for j in range((n-1)//2+1):
        v += b[j]-b[n-1-j]
        h.append(v)
    A.append([a-b[j] for j,a in enumerate(h)])
    if n <= 16:
        raw = definition_check(n,c)
        assert raw == raw[::-1] and h == raw[:len(h)]
    row = [Z(1)]
    for i in range(1,d+1):
        row.append(row[-1]*(D-i+1)//i)
    rows.append(row)
    g = h[:d+1]
    for j in range(d):
        a, row = g[j], rows[D-2*j]
        for i in range(1,d-j+1):
            g[j+i] -= a*row[i]
    g = list(map(int,g))
    assert all(a > 0 for a in g) and g[0] == factorial(n-1)
    if n == 8:
        assert g == [5040,147518,416724,85680]
    if not d:
        continue
    pts2 = witnesses(g,prev,pts)
    if pts2 is None:
        print("Inconclusive separator search, NOT a deficit: n =",n,flush=True)
        break
    last, prev, pts = n, g, pts2
    if n == 9:
        print("K9: G(-1), 16^3 G(-1/16), G(0) =",
              sum((-1)**i*a for i,a in enumerate(g)),
              sum((-1)**i*16**(d-i)*a for i,a in enumerate(g)),g[0],flush=True)
    if n == 16:
        print("Direct incidence-inverse coefficients match for n=2,...,16.",flush=True)
    if n % 100 == 0 or n == 512:
        print("through",n,"gamma degree / distinct negative roots",d,
              "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 235:
        break
print("Final consecutive n =",last,"gamma degree =",len(prev)-1,
      "number of alternating nonzero signs =",len(pts))
```
