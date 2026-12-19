```python
from fractions import Fraction as F
from itertools import groupby

def parents(internal, n):
    # All unlisted BFS degrees are 1.
    p = [-1]
    for i, d in enumerate(internal):
        assert i < len(p)
        p.extend([i] * (d - 1 + (i == 0)))
    assert len(p) == n
    return p

def subtrees(p, x):
    m = x.copy()
    for v in range(len(p) - 1, 0, -1):
        m[p[v]] += m[v]
    return m

def mean_row(p):
    n = len(p)
    s = subtrees(p, [1] * n)
    return F(2 * sum(t * (n - t) for t in s[1:]), n)

def powers(p):
    x = [1] * len(p)
    for h in range(161):
        m = subtrees(p, x)
        y = [sum(m[1:])]
        for v in range(1, len(p)):
            y.append(y[p[v]] + m[0] - 2 * m[v])
        a = b = 0
        for i in range(1, len(p)):
            if y[i] * x[a] < y[a] * x[i]:
                a = i
            if y[i] * x[b] > y[b] * x[i]:
                b = i
        yield h, F(y[a], x[a]), F(y[b], x[b])
        x = y
    raise ArithmeticError("power iteration limit")

def tight(p):
    for h, lo, hi in powers(p):
        if (hi - lo) * 10**12 < 1:
            return lo, hi

def variants(d, k, q):
    base = (d,) * (k-q) + (d-2,) * q + (3,) * q
    yield "sorted", base
    for degree in sorted({3, d-2}, reverse=True):
        i = base.index(degree)
        rest = base[:i] + base[i+1:]
        for j in range(i):
            yield f"{degree}->rank{j+1}", rest[:j] + (degree,) + rest[j:]

def micro_interval(lo, hi):
    return (lo * 10**6 // 1, -((-hi) * 10**6 // 1))

def runs(seq):
    return [(v, sum(1 for _ in g)) for v, g in groupby(seq)]

def certificate(cp, tp):
    for (h, cl, cu), (_, tl, tu) in zip(powers(cp), powers(tp)):
        if cu < tl:
            return f"h={h}: U(C)={cu} < L(T)={tl}"
        if tu < cl:
            return f"h={h}: U(T)={tu} < L(C)={cl}"

print("D k q n | distinct_BFS_lists mean_screened whole_degree_sequence_screened"
      " | min_gap_interval_in_millionths | near_minimizer")
nearest = None
global_lower = None
totals = [0, 0, 0, 0]
for d in (5, 7):
    for k in (d+2, 2*d+1, d*d, d*d+1, d*d+2):
        n = 2 + (d-1)*k
        cp = parents((d,) * k, n)
        cl, cu = tight(cp)
        for q in (2, 3):
            seen = set()
            screened = wins = 0
            best_upper = min_lower = None
            for label, seq in variants(d, k, q):
                assert seq not in seen
                seen.add(seq)
                tp = parents(seq, n)
                mean = mean_row(tp)
                if label == "sorted":
                    greedy_mean = mean
                assert mean >= greedy_mean
                if mean >= cu:
                    screened += 1
                # A screened list still needs refinement if it could be the
                # closest loss. Otherwise its exact mean suffices for both tasks.
                if mean >= cu and best_upper is not None and mean > best_upper:
                    tl = mean
                else:
                    tl, tu = tight(tp)
                    if tu < cl:
                        wins += 1
                        if wins == 1:
                            print("COUNTEREXAMPLE:", d, k, q, runs(seq + (1,)*(n-len(seq))),
                                  certificate(cp, tp))
                    elif tl <= cu:
                        raise ArithmeticError(("unresolved comparison", d, k, q, label))
                    if best_upper is None or tu < best_upper:
                        best_upper, best_label, best_seq = tu, label, seq
                min_lower = tl if min_lower is None else min(min_lower, tl)
            gap_lo, gap_hi = min_lower - cu, best_upper - cl
            whole = greedy_mean > cu
            print(d, k, q, n, "|", len(seen), screened, int(whole),
                  "|", micro_interval(gap_lo, gap_hi), "|", best_label)
            global_lower = gap_lo if global_lower is None else min(global_lower, gap_lo)
            if nearest is None or gap_hi < nearest[0]:
                nearest = (gap_hi, d, k, q, n, best_label, best_seq)
            for i, a in enumerate((len(seen), screened, int(whole), wins)):
                totals[i] += a

gap_hi, d, k, q, n, label, seq = nearest
cp, tp = parents((d,)*k, n), parents(seq, n)
print("Totals: lists, mean-screened lists, whole degree sequences excluded, wins:", totals)
print("Global minimum gap in millionths:", micro_interval(global_lower, gap_hi))
print("Closest witness:", (d,k,q,n,label), "BFS (degree,multiplicity):",
      runs(seq + (1,)*(n-len(seq))))
print("C and T radius intervals in millionths:",
      micro_interval(*tight(cp)), micro_interval(*tight(tp)))
print(certificate(cp, tp))
```
