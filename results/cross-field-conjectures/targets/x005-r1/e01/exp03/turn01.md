```python
from itertools import permutations
from collections import Counter

# A uniform suffix policy starts with the same memory for every mask in a group.
H = dict(A=1, B=2, C=4, D=12, E=9)
Q = "A B C D E AB BC AC AD DE EC BD BE".split()
n = len(Q)
bit = {g: 1 << i for i, g in enumerate(Q)}
low = (1 << n) - 1
T = sum(1 << (m*n + i) for m in range(16) for i, g in enumerate(Q)
        if all((m | H[h]) != 15 for h in g))
where = {c: sum(low << (m*n) for m in range(16) if m & (1 << (c-1)))
         for c in range(1, 5)}

def visit(c, z):
    a = z & where[c]
    return a | (a >> (n * (1 << (c-1))))

# Between colored vertices, Adam implements OR, Eve AND, and stopping gives T.
# Allow arbitrarily many uncolored switches in this first (stronger) test.
# An antichain of monomials specifies a monotone DNF; the empty monomial is T.
def polys(k):
    fs = [()]
    for m in range(1 << k):
        fs += [f + (m,) for f in fs if all((m & j) not in (m, j) for j in f)]
    return fs[1:]

F = [polys(k) for k in range(5)]
assert list(map(len, F)) == [1, 2, 5, 19, 167]

def evaluations(args, stop):
    mon = [stop]
    for v in args:
        mon += [u & v for u in mon]
    for f in F[len(args)]:
        z = 0
        for j in f:
            z |= mon[j]
        yield z, f

def good(z, *qs):
    return all(z & bit[q] for q in qs)

def bad(z, *qs):
    return not any(z & bit[q] for q in qs)

def show(z):
    return ' '.join(q for q in Q if z & bit[q])

def expr(f, labels):
    return ' OR '.join('(' + ' AND '.join('b'+str(c) for i,c in enumerate(labels)
                                           if m >> i & 1) + ')' if m else 'STOP'
                       for m in f)

# Independent seed calibration, including the final forced b2 on both exits.
b2 = visit(2, T)
b1, b3 = visit(1, b2), visit(3, b2)
seed = (b1 & b3) | visit(4, b1 | b3)
print("seed y, safe queried groups:", show(seed), flush=True)

tot = Counter()
examples = {}
for order in permutations(range(1, 5)):
    count = Counter()

    def scan(i, vals, defs):
        if i >= 0:
            c = order[i]
            for z, f in evaluations(vals, T):
                scan(i-1, [visit(c, z)] + vals, [f] + defs)
            return
        count["tails"] += 1
        # The two entries have independent uncolored formulas over the SAME b's.
        root = dict(evaluations([v & low for v in vals], low))
        rr = [z for z in root if good(z, 'AC', 'B')]
        yy = [z for z in rr if good(z, 'D', 'E') and
              bad(z, 'AD', 'DE', 'EC') and (good(z, 'BD') or good(z, 'BE'))]
        # At y the forced groups are {A,E} and {C,D}, with B in either:
        # E contains A, and D contains C, so testing BE or BD suffices.
        r2 = any(bad(z, 'AB', 'BC') for z in rr)
        count["y"] += bool(yy)
        count["r2"] += r2
        count["both_r2"] += bool(yy) and r2
        best = -1
        for y in yy:
            for r in rr:
                x = y & r
                score = int(bad(x, 'AB')) + int(bad(x, 'BC'))
                best = max(best, score)
                if score not in examples:
                    examples[score] = (
                        tuple(order),
                        {f'b{c} after visit': expr(f, order[j+1:])
                         for j, (c, f) in enumerate(zip(order, defs))},
                        {'y':expr(root[y], order), 'r':expr(root[r], order)},
                        {'y':show(y), 'r':show(r), 'x':show(x)})
        if best >= 0:
            count[f"best{best}"] += 1

    scan(3, [], [])
    assert count["tails"] == 190
    tot.update(count)
    print(''.join(map(str, order)), dict(sorted(count.items())), flush=True)

print("TOTAL (counts of colored continuation programs):", dict(sorted(tot.items())))
print("BEST witness in the unbounded-switch relaxation:", max(examples),
      examples[max(examples)] if examples else None)
```
