```python
from math import factorial, comb

N = 44
W = N + 4
H = [[0] * W for _ in range(N + 2)]
H[0][0] = 1
prev = {(): 1}
growth_checks = 0

for s in range(1, N + 2):
    cur = {}
    for p, f in prev.items():
        for r in range(len(p) + 1):
            if r == len(p):
                q = p + (1,)
            elif r == 0 or p[r-1] > p[r]:
                q = p[:r] + (p[r] + 1,) + p[r+1:]
            else:
                continue
            cur[q] = cur.get(q, 0) + f
    aa, fb, bb, up = ([0] * W for _ in range(4))
    for q, f in cur.items():
        i = q[0]
        a = 0
        if len(q) == 1 or q[0] > q[1]:
            a = prev[() if i == 1 else (i-1,) + q[1:]]
        b = f - a
        H[s][i] += f*f
        aa[i] += a*a
        fb[i] += f*b
        bb[i] += b*b
    assert sum(H[s]) == factorial(s)
    assert sum(H[s][:3]) == comb(2*s, s) // (s+1)
    if s >= 2:
        for p, f in prev.items():
            up[p[0]] += f * (s*f - cur[(p[0]+1,) + p[1:]])
        for i in range(s + 2):
            shifted = H[s-1][i-1] if i else 0
            old = H[s-1][i]
            assert aa[i] == shifted and fb[i] == up[i]
            assert fb[i] <= (s-1)*old and bb[i] >= old
            assert H[s][i] - shifted == 2*fb[i] - bb[i]
            assert i*old <= H[s][i] - shifted <= (2*s-3)*old
            growth_checks += 1
        assert H[s][s] - H[s-1][s-1] == 0
        assert H[s][s-1] - H[s-1][s-2] == 2*s-3
    prev = cur
del prev, cur

# Q[s][k] is the unnormalized, shifted growth at size s -> s+1.
Q = [[0]*W for _ in range(N+1)]
for s in range(1, N+1):
    for k in range(1, s+2):
        Q[s][k] = H[s+1][k] - H[s][k-1]
    assert Q[s][s+1] == 0

# For each offset c=(3m-4)-t, count coefficients, coefficients with a
# negative j-bound split, negative summed j-bound, negative exact split,
# and full D negative/zero/positive. Direct A,B use their own supports.
offsets = range(0, 9)
stats = {c: [0]*7 for c in offsets}
first = {}
high = [0, 0, 0]
example = None
for m in range(2, N+1):
    for n in range(m, N+1):
        for t in range(max(2, 3*m-4-max(offsets)), m+n+1):
            A = sum(H[m-1][i]*H[n+1][t-i]
                    for i in range(max(1, t-n-1), min(m-1, t-1)+1))
            B = sum(H[m][i]*H[n][t-i]
                    for i in range(max(1, t-n), min(m, t-1)+1))
            D = A-B
            lower = exact = 0
            badlower, badexact = [], []
            for i in range(max(1, t-n), min(m-1, t-1)+1):
                j = t-i
                L = (j*H[m-1][i] - Q[m-1][i])*H[n][j]
                E = H[m-1][i]*Q[n][j] - Q[m-1][i]*H[n][j]
                assert E >= L
                lower += L
                exact += E
                if L < 0:
                    badlower.append((i,j,L,E))
                if E < 0:
                    badexact.append((i,j,L,E))
            assert exact == D
            c = 3*m-4-t
            if c <= 0:
                assert not badlower and D >= 0
                high[(D > 0) - (D < 0) + 1] += 1
            if c in stats:
                row = stats[c]
                for k, v in enumerate((1, bool(badlower), lower < 0,
                                       bool(badexact), D < 0, D == 0, D > 0)):
                    row[k] += v
                for name, flag in (("lower", badlower), ("exact", badexact)):
                    if flag and (c,name) not in first:
                        first[c,name] = (m,n,t,flag[0],lower,A,B)
            if (m,n,t) == (4,4,7):
                example = (badlower, badexact, lower, A, B)
print("RSK max size, growth checks incl. zeros:", N+1, growth_checks)
print("t >= 3m-4, direct D counts (-,0,+):", high)
print("offset : tested, any negative lower split, negative lower sum, "
      "any negative exact split, D<0, D=0, D>0")
for c in offsets:
    print(c, stats[c])
print("first negative lower split one below:", first.get((1,"lower")))
print("first negative exact split by offset:",
      [(c,first[c,"exact"]) for c in offsets if (c,"exact") in first])
print("(4,4,7): bad lower/exact splits, lower sum, full A,B:", example)
```
