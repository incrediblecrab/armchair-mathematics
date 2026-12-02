```python
from math import comb, factorial
from collections import Counter

# Test whether the observed shoulder contraction persists forever by checking
# the whole-row 1/3 criterion. Outside the row, the coefficients stay zero.
N = 256
fac = [factorial(i) for i in range(N + 1)]
U = [fac.copy() for _ in range(N + 1)]
U[0] = [1] + [0] * N
for m in range(1, N):
    c = [comb(m, i) for i in range(m + 1)]
    b = [v*v for v in c]
    e = [0] + [c[i]*(c[i]-c[i-1]) for i in range(1, m + 1)]
    for k in range(1, m + 1):
        left, mid, right = U[k-1:k+2]
        U[k][m+1] = (
            sum(b[i]*left[i]*right[m-i] for i in range(m+1))
            - sum(e[i]*mid[i]*mid[m+1-i] for i in range(1,m+1))
        )

def ceildiv(x, y):
    return -(-x//y)

def exact_stencil(p, k, d):
    a = [p[j] if 0 <= j < len(p) else 0 for j in range(k-d, k+d+1)]
    original = a.copy()
    for _ in range(d-1):
        a = [y*y-x*z for x,y,z in zip(a,a[1:],a[2:])]
    x,y,z = a
    return original, x*z, y*y

def certify(n, p, bits):
    s = 1 << bits
    q = []
    for k in range(1,n+1):
        num, den = s*p[k-1]*p[k+1], p[k]**2
        q.append((num//den, ceildiv(num,den)))
    inside = [i for i in range(n)
              if (31*n-16*(i+1))**2 <= 512*n*n <= (33*n-16*(i+1))**2]
    outside = [i for i in range(n) if i < inside[0] or i > inside[-1]]
    peak_in_shoulder = []
    repairs = 0
    for d in range(16):
        for i,(l,h) in enumerate(q):
            if h < s:
                continue
            stencil, num, den = exact_stencil(p,i+1,d+1)
            repairs += 1
            if num >= den:
                delta = den-num
                print("Exact stencil obstruction: n,k,L-depth =", (n,i+1,d+1),
                      "negative" if delta < 0 else "zero",
                      "abs(entry).bit_length() =", abs(delta).bit_length(),
                      "original stencil =", stencil, flush=True)
                return "negative" if delta < 0 else "zero", d, peak_in_shoulder, repairs
            assert den > 0
            q[i] = (s*num//den, ceildiv(s*num,den))
            if q[i][1] >= s:
                return "precision", d, peak_in_shoulder, repairs

        peak_in_shoulder.append(max(q[i][0] for i in inside) >
                                max(q[i][1] for i in outside))
        if 3*max(h for l,h in q) <= s:
            return "certified", d, peak_in_shoulder, repairs

        new = [(0,0)]
        for (ll,lh),(cl,ch),(rl,rh) in zip(q,q[1:],q[2:]):
            low = cl*cl*(s-lh)*(s-rh) // (s*(s-cl)**2)
            high = ceildiv(ch*ch*(s-ll)*(s-rl), s*(s-ch)**2)
            new.append((low,high))
        q = new + [(0,0)]
    return "not certified", 15, peak_in_shoulder, repairs

groups = {}
peaks, examined = Counter(), Counter()
total_repairs = 0
for n in range(64,N+1):
    p = [0] + [U[k][n]-U[k-1][n] for k in range(1,n+1)] + [0]
    assert sum(p) == fac[n] and min(p[1:-1]) > 0
    assert U[2][n] == comb(2*n,n)//(n+1) and p[-3:-1] == [(n-1)**2,1]
    bits = 256
    while True:
        status,d,locations,repairs = certify(n,p,bits)
        total_repairs += repairs
        if status != "precision":
            break
        bits *= 2
    groups.setdefault((status,d),[]).append(n)
    for t,located in enumerate(locations):
        examined[t] += 1
        peaks[t] += int(located)

for (status,d),ns in groups.items():
    label = (ns[0],ns[-1]) if len(ns) == ns[-1]-ns[0]+1 else ns
    print(status, "ratio depth", d, "row count", len(ns), "n range/list", label)
print("Whole-row maximum proved inside shoulder / rows examined, by ratio depth:",
      [(t,peaks[t],examined[t]) for t in sorted(examined)])
print("Exact stencil repairs:",total_repairs)
```
