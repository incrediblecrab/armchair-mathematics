```python
from collections import Counter, defaultdict
from functools import lru_cache

# H = product_{i != j} (1-x_i/x_j)(1-z*x_i/x_j).
H = {((0, 0, 0), 0): 1}
for i in range(3):
    for j in range(3):
        if i == j:
            continue
        for e in (0, 1):
            nxt = Counter(H)
            for (d, h), c in H.items():
                v = list(d)
                v[i] += 1
                v[j] -= 1
                nxt[tuple(v), h + e] -= c
            H = {key: c for key, c in nxt.items() if c}
assert [H.get(((0, 0, 0), h), 0) for h in range(7)] == [6,12,18,18,18,12,6]
orbit = defaultdict(Counter)
for (d, h), c in H.items():
    orbit[tuple(sorted(d))][h] += c
assert max(max(map(abs, d)) for d in orbit) == 4

def qints(lengths, J):
    f = [1] + [0]*J
    for n in lengths:
        g = []
        acc = 0
        for j, v in enumerate(f):
            acc += v
            if j >= n:
                acc -= f[j-n]
            g.append(acc)
        f = g
    return f

def gauss_product(rectangles, L):
    # A rectangle (r,s) denotes {r+s choose r}_z.
    ex = Counter()
    for r, s in rectangles:
        r, s = sorted((r, s))
        for i in range(1, min(r, L)+1):
            ex[i] -= 1
        for i in range(s+1, min(s+r, L)+1):
            ex[i] += 1
    f = [1] + [0]*L
    for i, n in ex.items():
        for _ in range(-n):
            for j in range(i, L+1):
                f[j] += f[j-i]
        for _ in range(n):
            for j in range(L, i-1, -1):
                f[j] -= f[j-i]
    assert min(f) >= 0
    return f

def conv(a, b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(len(a))]

def run(m, J):
    s, a, b = 2*m, 3*m+1, 3*m-1
    g0 = 3*m*m+1
    plus, minus = [0]*(J+1), [0]*(J+1)
    central = []
    for d, hz in orbit.items():
        x, y, z = (s-i for i in d)
        if min(x,y,z) < 0:
            continue
        for p in (0,1,2):
            u = a-p
            v = x+y-u
            if not (0 <= v <= b and v <= x <= u):
                continue
            rect = ((p,2-p), (v,b-v), (x-v,u-x))
            gap = g0 - sum(r*l for r,l in rect)
            assert gap == p*(p+m-1) + p*d[2] + sum(i*i for i in d)//2
            assert gap >= 0
            if not any(d):
                central.append(gap)
            L = J-gap-min(hz)
            if L < 0:
                continue
            f = gauss_product(rect, L)
            for h, c in hz.items():
                start = gap+h
                dest = plus if c > 0 else minus
                for j in range(start, J+1):
                    dest[j] += abs(c)*f[j-start]
    assert central == [0,m,2*m+2]

    # F_lambda / CT(H) = product_{l=2}^s [l][l+2][l+4] / 6.
    hook = qints((l+i for l in range(2,s+1) for i in (0,2,4)), J)
    plus, minus = conv(hook, plus), conv(hook, minus)
    net = [p-n for p,n in zip(plus,minus)]
    assert all(v % 6 == 0 for v in net)
    A = [v//6 for v in net]  # A[j] = [t^(9m^2+9m+1-j)] primal coefficient
    fac = qints(range(1,6*m+1), J)
    assert A[:m+2] == fac[:m+2]
    # Divide the reversed edge series by [6m]! (unit constant term).
    ratio = []
    for j in range(J+1):
        ratio.append(A[j]-sum(r*fac[j-i] for i,r in enumerate(ratio) if r))
    return A, plus, minus, fac, ratio

ms = list(range(1,65)) + [80,96,128,192,256]
count = 0
nonpos = []
first_departures = Counter()
for m in ms:
    J = 2*m+6
    A, P, N, F, Q = run(m, J)
    j1, j2 = m+2, 2*m+2
    count += J-j1+1
    nonpos.extend((m,j,9*m*m+9*m+1-j,A[j]) for j in range(j1,J+1) if A[j] <= 0)
    first = next((j for j in range(j1,J+1) if A[j] != F[j]), None)
    first_departures[None if first is None else first-j1] += 1
    if m in (1,2,3,4,8,16):
        print("m, E, first unprotected (j, 6A+, 6A-, A), second window (j2-2..j2+2):",
              m, 9*m*m+9*m+1, (j1,P[j1],N[j1],A[j1]), A[j2-2:j2+3])
        if m in (4,8):
            print("  second threshold (positive mass, negative mass, net/6):",
                  P[j2], N[j2], A[j2])
    if m in (4,8,16,32,64,128,256):
        print("m, first changed offset, ratio coefficients at j1..j1+3 and j2-2..j2+4:",
              m, first, Q[j1:j1+4], Q[j2-2:j2+5])
print("tested m:", ms)
print("unprotected coefficients tested:", count, "nonpositive:", nonpos[:20],
      "total nonpositive:", len(nonpos))
print("first departure from [6m]! relative to m+2:", dict(first_departures))
```
