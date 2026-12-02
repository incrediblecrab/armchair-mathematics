```python
N = 24
A = (0, 2, 0, 0, 0)
B = (1, 0, 0, 1, 0)
cells = [(i, c) for i in range(1, N + 1) for c in range(1, 8) if (i + c) % 2]

def max_chain(entries):
    ends = []
    best = 0
    for c, i, f in sorted(entries):
        h = f + max((v for d, j, v in ends if d < c and abs(i - j) <= c - d),
                    default=0)
        ends.append((c, i, h))
        best = max(best, h)
    return best

def array_counts(k):
    boundary = [(1, 0, k[0]), (7, 0, k[4])]
    boundary += [(2*c, -1, k[c]) for c in range(1, 4)]
    entries = [e for e in boundary if e[2]]
    counts = [0] * (N + 1)
    assert max_chain(entries) <= 2

    def visit(start, weight):
        counts[weight] += 1
        for t in range(start, len(cells)):
            i, c = cells[t]
            if weight + i > N:
                break
            for f in range(1, min(2, (N - weight) // i) + 1):
                entries.append((c, i, f))
                ok = max_chain(entries) <= 2
                if ok:
                    visit(t + 1, weight + i*f)
                entries.pop()
                if not ok:
                    break

    visit(0, 0)
    return counts

def theta_exponents(k):
    lam = {i: sum(k[i:]) for i in range(1, 5)}
    return sorted(e for i in range(1, 5) for j in range(i + 1, 5)
                  for e in (lam[i] - lam[j] - i + j, lam[i] + lam[j] + 9 - i - j))

exps = theta_exponents(A)
assert exps == theta_exponents(B)
rhs = [1] + [0] * N
for d in range(1, N + 1):
    b = 3 + int(d % 2 == 0) - 4 * int(d % 12 == 0)
    b -= sum(int((d - e) % 12 == 0) + int((d + e) % 12 == 0) for e in exps)
    assert b == int(d % 12 != 0) + int(d % 4 == 2)
    for _ in range(b):
        for w in range(d, N + 1):
            rhs[w] += rhs[w - d]

a, b = array_counts(A), array_counts(B)
print("theta exponents:", exps)
print("weights 0..24")
print(A, a)
print(B, b)
print("RHS:", rhs)
print("first discrepancy (weight, A, B, RHS):",
      next(((w, a[w], b[w], rhs[w]) for w in range(N + 1)
            if not (a[w] == b[w] == rhs[w])), None))
```
