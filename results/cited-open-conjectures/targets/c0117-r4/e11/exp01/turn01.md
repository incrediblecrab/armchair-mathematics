```python
from collections import defaultdict
from math import factorial

N = 34

def top(lam):
    return (lam[0] + 1,) + lam[1:] if lam else (1,)

def stay(v):
    out = defaultdict(int)
    for lam, f in v.items():
        for i in range(1, len(lam)):
            if lam[i] < lam[i-1]:
                out[lam[:i] + (lam[i]+1,) + lam[i+1:]] += f
        out[lam + (1,)] += f
    return dict(out)

def dot(v, w):
    return sum(f * w.get(lam, 0) for lam, f in v.items())

def norm(v):
    return sum(f*f for f in v.values())

rows = [{0: {(): 1}}]
for n in range(1, N+3):
    prev = rows[-1]
    row = {}
    for k in range(1, n+1):
        block = stay(prev.get(k, {}))
        for lam, f in prev.get(k-1, {}).items():
            dest = top(lam)
            block[dest] = block.get(dest, 0) + f
        row[k] = block
    assert sum(map(norm, row.values())) == factorial(n)
    rows.append(row)

stats = defaultdict(lambda: [0, 0, 0])
firstneg = {}
by_deficit = defaultdict(list)

for s in range(1, N+1):
    for k in range(1, s+1):
        v = rows[s][k]
        w = rows[s].get(k-1, {})
        u = rows[s+1][k]
        b = {top(lam): f for lam, f in w.items()}
        c = {top(lam): f for lam, f in rows[s+1].get(k-1, {}).items()}
        a = stay(v)
        aa, ab = stay(a), stay(b)
        H, L, p, q = norm(v), norm(w), norm(a), dot(a, b)
        H1 = norm(u)
        Q = p + 2*q
        Q1 = norm(rows[s+2][k]) - norm(c)
        M = H*Q1 - H1*Q
        assert H1 == Q + L

        # Group the four tableau histories by their latest first hit of k:
        # all hit by s; latest at s+1; latest at s+2.
        core = H*norm(aa) - p*p
        mid = H*(2*dot(aa, ab) + norm(ab)) - (H1*Q - p*p)
        late = 2*H*(dot(aa, c) + dot(ab, c))
        assert core >= 0 and M == core + mid + late

        # For Z=B* u and w'=v_{s+1,k-1}, the full down identity gives
        # A_{k-1}* w'=(s+1)w-Z. Also B* A_k=A_{k-1} B*.
        Z = {lam: u[top(lam)] for lam in w}
        assert late == 2*H*((s+1)*dot(Z, w) - norm(Z))

        # With y=B*Av and yplus=B_{k+1}* A_{k+1}v_{s,k+1},
        # A_k* u=s v-yplus. Regroup as a variance plus a boundary term.
        y = {lam: a.get(top(lam), 0) for lam in w}
        ap = stay(rows[s].get(k+1, {}))
        yp = {lam: ap.get(top(lam), 0) for lam in v}
        g = dot(v, yp)
        assert q == dot(w, y) and Q == s*H + q - g
        variance = H*norm(yp) - g*g
        boundary = H*((s+1)*L - norm(y)) + g*(L+2*q) - q*(L+q)
        assert variance >= 0 and M == variance + boundary

        vals = dict(core=core, latest_at_s1=mid, latest_at_s2=late,
                    all_crossings=mid+late, DU_variance=variance,
                    DU_boundary=boundary, margin=M,
                    raw_logconvex=H*norm(rows[s+2][k])-H1**2)
        for label, x in vals.items():
            stats[label][(x > 0) - (x < 0) + 1] += 1
            if x < 0 and label not in firstneg:
                firstneg[label] = (s, k, vals.copy(), (H, H1, Q, Q1))
        by_deficit[s-k].append((s, k, mid+late, boundary, M))

print("range: 1 <= k <= s <=", N, "; counts (negative, zero, positive)")
for label, counts in stats.items():
    print(label, counts)
for label in firstneg:
    print("first negative", label, firstneg[label])
for d in range(8):
    data = by_deficit[d]
    print("s-k =", d, "negative counts (crossings, DU boundary, margin):",
          [sum(z[i] < 0 for z in data) for i in (2, 3, 4)])
```
