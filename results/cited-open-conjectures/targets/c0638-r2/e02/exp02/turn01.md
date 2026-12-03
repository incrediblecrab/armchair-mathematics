```python
from math import comb, factorial, prod

def surrogate(n, j):
    r = n - j
    term = factorial(r) * comb(n, r)**2
    total = term
    for s in range(1, r + 1):
        a = j + s
        term, rem = divmod(term * (r - s + 1) * (2*a - 1) * (2*a - 2),
                           a*a * s * (2*j + s - 1))
        assert rem == 0
        total += (-1)**s * term
    return total

def dimension(shape):
    b = [v + len(shape) - 1 - i for i, v in enumerate(shape)]
    v = prod(x - y for i, x in enumerate(b) for y in b[i+1:])
    f, rem = divmod(factorial(sum(shape)) * v, prod(map(factorial, b)))
    assert rem == 0
    return f

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

def direct_rsk(n, j):
    result = 0
    for tail in partitions(n-j, j):
        shape = (j,) + tail
        hooks = prod(row-c + sum(t > c for t in shape[i+1:])
                     for i, row in enumerate(shape) for c in range(row))
        f, rem = divmod(factorial(n), hooks)
        assert rem == 0
        result += f*f
    return result

scale = 10**9
def floor9(a, b):
    return scale*a//b

ms = list(range(3, 257)) + [512, 1024, 2048, 4096, 8192]
samples = {3, 4, 8, 16, 32, 65, 128, 256, 512, 1024, 2048, 4096, 8192}
bad_P, bad_U, bad_change = [], [], []
best = None
print("Scaled columns: R_P-1, m! q_lower, m^2(m+1)! q_center, "
      "q_lower/(m^3 q_center) are floored in units of 10^-9; "
      "last pair encloses m!(C_P-C_U) in the same units.")
for m in ms:
    n, k = 2*m, m-1
    ul, uc, ur = (surrogate(n, j) for j in (k-1, k, k+1))
    cat = comb(n, m)//(m+1)
    shapes = [(m+1, m-1), (m, m-1, 1), (m-1, m-1, 2), (m-1, m-1, 1, 1)]
    dims = [dimension(shape) for shape in shapes]
    ratios = [(3*m, m+2), (2*(m*m-1), m+2),
              ((m-1)*(m-2), 2), (m*m*(m-1), 2*(m+2))]
    assert all(f*b == cat*a for f, (a, b) in zip(dims, ratios))
    L, C = sum(f*f for f in dims), cat*cat
    pl, pc, pr = ul-L, uc-C, ur
    assert min(pl, pc, pr) > 0
    if m <= 12:
        assert (pl, pc, pr) == tuple(direct_rsk(n, j) for j in (k-1, k, k+1))
    minor = pc*pc - pl*pr
    if minor <= 0:
        bad_P.append(m)
    if uc*uc <= ul*ur:
        bad_U.append(m)
    # exp(C_P-C_U) = top/bot because the upper neighbor is unchanged.
    top, bot = pc*pc*ul, uc*uc*pl
    diff = top-bot
    if diff <= 0:
        bad_change.append(m)
    if m <= 65 and (best is None or minor*best[2] < best[1]*pl*pr):
        best = (m, minor, pl*pr)
    if m in (3, 8):
        print("exact m, U, P, four lower dimensions, P minor:",
              m, (ul, uc, ur), (pl, pc, pr), dims, minor)
    if m in samples:
        fac = factorial(m)
        # 1-1/x <= log(x) <= x-1, for x=top/bot.
        log_lo = floor9(fac*diff, top)
        log_hi = -((-scale*fac*diff)//bot)
        print(m, floor9(minor, pl*pr), floor9(fac*L, ul),
              floor9(m*m*(m+1)*fac*C, uc), floor9(L*uc, m**3*C*ul),
              (log_lo, log_hi))
print("tested:", len(ms), "nonpositive P minors:", bad_P,
      "nonpositive U minors:", bad_U, "nonpositive curvature changes:", bad_change)
print("minimum R_P-1 for 3<=m<=65: m, floor9 =", best[0], floor9(best[1], best[2]))
```
