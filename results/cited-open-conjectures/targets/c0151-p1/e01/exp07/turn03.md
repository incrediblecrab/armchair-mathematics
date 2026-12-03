```python
from math import isqrt
from functools import lru_cache
from collections import Counter
from time import monotonic

# Independent large-p certificate: try a uniform strict margin, including
# omega=2, with no triangle-free theorem and no floating-point trigonometry.
M, B, P, J = 4096, 1 << 20, 89, 12
H, G = 840, 120

@lru_cache(None)
def cosbox(t):
    if t == 0:
        return B, B
    if t > M//2:
        return cosbox(M-t)
    if t == M//4:
        return 0, 0
    if t > M//4:
        l, u = cosbox(M//2-t)
        return -u, -l
    l, u = cosbox(2*t)
    low, high = (B+l)*B//2, (B+u)*B//2
    return isqrt(low), 1+isqrt(high-1)

sinbox = [cosbox((M//4-t) % M) for t in range(M)]

@lru_cache(None)
def sinrange(j, l, u):
    x, y = j*l, j*u
    lo = min(sinbox[x % M][0], sinbox[y % M][0])
    hi = max(sinbox[x % M][1], sinbox[y % M][1])
    if (3*M//4-x) % M <= y-x:
        lo = -B
    if (M//4-x) % M <= y-x:
        hi = B
    return lo, hi

def inner(h, l, u):
    # Signed differences of floor(p*v/h) are floor or ceil of the
    # corresponding scaled grid differences, so the unexpanded band suffices.
    den = 2*P*M
    return -((-h*(2*P*l+M))//den), h*(2*P*u-M)//den

def prefix_rows(h):
    rows = []
    for i in range(1, 7):
        row = [0]*(h//2+1)
        for t in range(1, h//2+1):
            r = i*t % h
            row[min(r, h-r)] |= 1 << t
        for r in range(1, len(row)):
            row[r] |= row[r-1]
        rows.append(row)
    return rows

rows = prefix_rows(H)

@lru_cache(maxsize=60000)
def ap_size(bands):
    candidates = (1 << (H//2+1))-2
    for i, row in enumerate(rows, 1):
        keep = 0
        for l,u in bands:
            if l <= u:
                keep |= row[u] ^ row[l-1]
        candidates &= keep
        if not candidates:
            return i
    return 7

@lru_cache(maxsize=60000)
def grid_clique(k, bands):
    steps = {z for l,u in bands for t in range(l,u+1) for z in (t,G-t)}
    assert 0 not in steps
    S = sum(1 << z for z in steps)
    doubled = S + (S << G)
    budget = 1200
    def find(common, need):
        nonlocal budget
        if need == 1:
            return bool(common)
        while common.bit_count() >= need and budget:
            bit = common & -common
            common -= bit
            budget -= 1
            v = bit.bit_length()-1
            if find(common & (doubled >> (G-v)), need-1):
                return True
        return False
    return find(S, k-1)

def bound_box(L, U, num, den):
    # s+/p^2 = degree/p - s-/p^2. The expanded-band continuous Fourier
    # coefficient is sinc(pi*j/p) times the normalized discrete coefficient.
    A = 2*min(U[3]-L[0], U[1]-L[0]+U[3]-L[2])*B*B
    T = M*B*B
    apbands = (inner(H,U[0],L[1]), inner(H,U[2],L[3]))
    w = max(2, ap_size(apbands))
    for j in range(J+1):
        if j:
            v = (sinrange(j,L[1],U[1])[1] + sinrange(j,L[3],U[3])[1]
                 - sinrange(j,L[0],U[0])[0] - sinrange(j,L[2],U[2])[0])
            # pi < 22/7; rounding the lower bound on |negative mode| down.
            t = 7*max(0, -v)//(22*j)
            A -= 2*M*t*t
        if den*w*w*A <= num*(w-1)**2*T:
            return ("edge" if w == 2 else "AP", w, j)
    if max(u-l for l,u in zip(L,U)) <= M//32:
        k = next((k for k in range(w+1, 8)
                  if den*k*k*A <= num*(k-1)**2*T), None)
        if k is not None:
            bands = (inner(G,U[0],L[1]), inner(G,U[2],L[3]))
            if grid_clique(k, bands):
                return "grid", k, J
    return None

start = monotonic()
for num, den in [(9,10), (15,16), (99,100)]:
    left = M*(P-4)//(8*P)
    stack = [((left,)*4,(M//2,)*4)]
    nodes, stats, mode, failure = 0, Counter(), Counter(), None
    while stack:
        if monotonic()-start > 235:
            failure = "time budget"
            break
        L,U = stack.pop()
        L = tuple(max(L[:i+1]) for i in range(4))
        U = tuple(min(U[i:]) for i in range(4))
        if any(l > u for l,u in zip(L,U)):
            continue
        nodes += 1
        cert = bound_box(L,U,num,den)
        if cert:
            kind,k,j = cert
            stats[kind,k] += 1
            mode[j] += 1
            continue
        i = max(range(4),key=lambda i:U[i]-L[i])
        if U[i]-L[i] <= 1:
            failure = L,U
            break
        mid = (L[i]+U[i])//2
        stack.append((L[:i]+(mid,)+L[i+1:],U))
        stack.append((L,U[:i]+(mid,)+U[i+1:]))
    print("squared ratio threshold", (num,den), "all p>=89:", failure is None,
          "nodes", nodes, "leaves", sum(stats.values()), "failure", failure, flush=True)
    print("leaf types", sorted(stats.items()), "last modes", sorted(mode.items()), flush=True)
    if failure is None or failure == "time budget":
        break
```
