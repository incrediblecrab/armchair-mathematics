```python
from itertools import accumulate, islice
from operator import neg, sub
from time import monotonic

def mul(v, k):
    if k < len(v):
        v[k:] = map(sub, v[k:], v)

def div(v, k):
    for r in range(min(k, len(v))):
        v[r::k] = accumulate(v[r::k])

def unfold(v, degree, target):
    # v stores the left half of (1-q)G, which is anti-reciprocal.
    first, last = len(v), min(target, degree)
    if first <= last:
        v.extend(map(neg, reversed(v[degree-last:degree-first+1])))
    v.extend([0] * (target+1-len(v)))
    assert len(v) == target+1

def initial(m):
    v = [1]
    for j in range(1, m+1):
        unfold(v, 5*m*(j-1)+1, (5*m*j+1)//2)
        mul(v, 5*m+j)
        div(v, j)
    return v

def advance(v, m):
    unfold(v, 5*m*m+1, (5*(m+5)**2+1)//2)
    for k in range(1, 31):
        mul(v, 6*m+k)
        div(v, m+k if k <= 5 else 5*m+k-5)

def oracle(m, t):
    z = [1] + [0]*t
    for k in (*range(2, m+1), 2*m-1, 3*m-1):
        for i in range(k, t+1):
            z[i] += z[i-k]
    for k in (1, *range(5*m+1, 6*m+1)):
        for i in range(t, k-1, -1):
            z[i] -= z[i-k]
    return z[t]

def scan(n, d):
    m = 5*n
    L, T = 25*m+15, (5*m*m-5*m+4)//2
    p = [d[0], *map(sub, islice(d, 1, T+1), d)]
    runs = []
    for s, x in enumerate(p):
        if x < 0:
            if runs and s == runs[-1][1]+1:
                runs[-1][1] = s
            else:
                runs.append([s, s])

    B = [0]*(T-L+1)
    h = 0
    while (lo := m*h-h//2) <= T:
        w = h//2-(h+2)//3+1
        if w:
            # A negative window must meet a negative run. Merge overlaps
            # when enumerating the possible right endpoints of such windows.
            first = max(0, L-lo)
            for i, j in runs:
                if i > T-lo:
                    break
                last = min(T-lo, j+w-1)
                for s in range(max(first, i), last+1):
                    x = d[s] - (d[s-w] if s >= w else 0)
                    if x < 0:
                        B[s+lo-L] -= x
                first = max(first, last+1)
        h += 1

    div(p, 2*m-1)
    div(p, 3*m-1)
    bt, bb, ba, ties = None, 0, 1, 0
    drops = zeros = 0
    min_t = L
    prev_b, prev_a = 0, 1
    for t, b in enumerate(B, L):
        a = p[t]+b
        assert a >= 0
        if b > a:
            c = oracle(m, t)
            assert c == a-b < 0
            print("COUNTEREXAMPLE (n,t,B,A,oracle)", (n,t,b,a,c), flush=True)
            return
        if p[t] < p[min_t]:
            min_t = t
        zeros += p[t] == 0
        if a:
            cross = b*ba-bb*a
            if bt is None or cross > 0:
                bt, bb, ba, ties = t, b, a, 1
            elif cross == 0:
                ties += 1
            drops += b*prev_a < prev_b*a
            prev_b, prev_a = b, a

    assert bt is not None
    center_max = B[-1]*ba == bb*(p[T]+B[-1])
    print("scan", (n,L,T,T-L+1,bt,ties,center_max,10**12*bb//ba,
                   drops,zeros,min_t), flush=True)
    if not center_max:
        print("off-center (n,t,B,A; center B,A)",
              (n,bt,bb,ba,B[-1],p[T]+B[-1]), flush=True)
    return bb, ba, bt, T-L+1

print("fields n,L,T,count,first_argmax,ties,center_max,"
      "floor(10^12*max_ratio),adjacent_drops,zero_coefficients,argmin", flush=True)
start = monotonic()
d = initial(455)
total = 0
record = None
for n in range(91, 131):
    tick = monotonic()
    if n > 91:
        advance(d, 5*(n-1))
    row = scan(n, d)
    if row is None:
        break
    b, a, t, count = row
    total += count
    if record is None or b*record[3] > record[2]*a:
        record = (n,t,b,a)
    if monotonic()-start + max(20, 1.5*(monotonic()-tick)) > 260:
        break
print("batch degrees", total, "exact batch maximum (n,t,B,A)", record, flush=True)
```
