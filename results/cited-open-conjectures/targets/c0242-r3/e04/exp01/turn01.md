```python
from collections import Counter, defaultdict
from math import comb
from sympy import isprime

def add(x, y, p):
    return tuple((a+b) % p for a, b in zip(x, y))

def sub(x, y, p):
    return tuple((a-b) % p for a, b in zip(x, y))

zero = (0, 0, 0, 0)

def columns(h):
    r = h-3
    return [tuple((-1)**(i-t)*comb(r, i-t) if t <= i <= t+r else 0
                  for t in range(4)) for i in range(h+1)]

def subset_table(cols, p):
    tab = [zero]
    for c in cols:
        tab += [add(x, c, p) for x in tab]
    return tab

def signature(bits, cols, p):
    v = zero
    while bits:
        b = bits & -bits
        v = add(v, cols[b.bit_length()-1], p)
        bits ^= b
    return v

def extend(states, length, n, p):
    # L_i=F(i), R_i=F(n-i). Equality of the two signatures tests
    # all four shifted differences, including when only modular cancellation holds.
    h = n-p
    left = columns(h)
    right = left[::-1]
    a = subset_table(left[length:], p)
    b = subset_table(right[length:], p)
    lookup = defaultdict(list)
    for j, v in enumerate(b):
        lookup[v].append(j)
    lv = {i: signature(i, left, p) for i, _ in states}
    rv = {j: signature(j, right, p) for _, j in states}
    offsets = {sub(lv[i], rv[j], p) for i, j in states}
    extensions = {d: [(i, j) for i, v in enumerate(a)
                       for j in lookup.get(add(v, d, p), ())]
                  for d in offsets}
    out = [(i | (u << length), j | (v << length))
           for i, j in states for u, v in extensions[sub(lv[i], rv[j], p)]
           if (i | (u << length)) & 1 == 0]
    return out, h+1

def thirds(states, n):
    p = 2749
    h = n-3*p
    assert h >= 3 and 2**(3+h-3-1) < p
    mask = (1 << (h+1))-1
    cols = columns(h)
    a = subset_table(cols, p)
    b = subset_table(cols[::-1], p)
    # Delta_p^3 F = -L + 3A - 3B_reversed + R_reversed.
    ends = Counter(sub(a[l & mask], b[r & mask], p) for l, r in states)
    matches = Counter()
    central_pal = Counter()
    central_fold = defaultdict(set)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            d = tuple(3*(x-y) % p for x, y in zip(v, w))
            if d in ends:
                matches[d] += 1
                central_pal[d] += (i == j)
                central_fold[d].add((i & ~j, j & ~i))
    pal = sum(central_pal[sub(a[l & mask], b[r & mask], p)]
              for l, r in states if l == r)
    print("  p=2749: end states admitting an inner pair",
          sum(m for d, m in ends.items() if matches[d]),
          "joined assignments", sum(m*matches[d] for d, m in ends.items()),
          "palindromic on all assigned layers", pal,
          "distinct folded inner words",
          len(set().union(*(central_fold[d] for d in ends))), flush=True)

for n in (8247, 8252, 8253):
    states, length = [(0, 0)], 0
    print("n =", n, "(complement normalized by F(0)=0)", flush=True)
    for p in (8243, 8237, 8233, 8231, 8221, 8219):
        assert isprime(p)
        states, length = extend(states, length, n, p)
        folded = {(l & ~r, r & ~l) for l, r in states}
        print("  p", p, "end length", length, "joined end pairs", len(states),
              "palindromic end pairs", sum(l == r for l, r in states),
              "distinct D prefixes", len(folded), flush=True)
    if n >= 8252:
        thirds(states, n)
    print("  first nonzero D index histogram:",
          sorted(Counter(((l^r) & -(l^r)).bit_length()-1
                         for l, r in states if l != r).items()), flush=True)
```
