```python
from itertools import product

# Internal colors 0,1,2,3 stand for 1,2,3,4; hub color is 3.
# In each fully marked hub face (hub,x,y), color its inserted vertex
# with the member of {0,1,2} missing from {x,y}. This satisfies the hub
# and every inner vertex, even if the inner cycle uses only two colors.
states = list(product(range(3), range(4), range(16)))
n = len(states)
I = tuple(1 << s for s in range(n))

def step(direction, marked, fixed_inner=None):
    rows = []
    for x, o, mask in states:
        row = 0
        if fixed_inner is None or x == fixed_inner:
            if direction == "H":
                for y in range(3):
                    if x == y or (marked and o in (x, y)):
                        continue
                    for z in ((1, 2, 4, 8) if marked else (0,)):
                        m = mask | (1 << x) | (1 << y) | z
                        row |= 1 << (16 * (4*y + o) + m)
            else:
                for p in range(4):
                    if marked and len({x, o, p}) != 3:
                        continue
                    for z in ((1, 2, 4, 8) if marked else (0,)):
                        if (mask | (1 << x) | (1 << p) | z).bit_count() < 3:
                            continue
                        m = (1 << o) | (1 << x) | z
                        row |= 1 << (16 * (4*x + p) + m)
        rows.append(row)
    return tuple(rows)

def mul(A, B):
    by_row = {0: 0}
    out = []
    for r in A:
        if r not in by_row:
            v, t = 0, r
            while t:
                b = t & -t
                v |= B[b.bit_length()-1]
                t ^= b
            by_row[r] = v
        out.append(by_row[r])
    return tuple(out)

def diag(A):
    return sum(bool(row & (1 << s)) for s, row in enumerate(A))

letters = {d+str(m): step(d, m) for d in "HV" for m in (0, 1)}
def word(w):
    A = I
    for a in w:
        A = mul(A, letters[a])
    return A

tile = ["H1", "H1", "V0", "V0"]
A, i = I, 0
for a in tile * 6:
    A = mul(A, step(a[0], int(a[1]), fixed_inner=i % 3))
    i += a[0] == "H"
print("123-periodic branch, closing states:", diag(A))
assert diag(A) == 0
evens = []
for j in range(6):
    triple = [(2*j+k) % 3 for k in range(3)]
    evens.append([o+1 for o in range(4) if o not in triple])
print("even outer palettes from marked corners alone:", evens)
print("odd outer neighbor palettes:",
      [sorted({4, (2*j+2) % 3 + 1}) for j in range(6)])
print("same graph, unrestricted closing states:", diag(word(tile * 6)))

def powers(label, long, short):
    # Test the whole product L^k S before taking its diagonal. Equality
    # of entire Boolean powers, not just of traces, certifies periodicity.
    L, S = word(long), word(short)
    A, seen, traces = I, {}, []
    while A not in seen and len(seen) < 100:
        seen[A] = len(seen)
        traces.append(diag(mul(A, S)))
        A = mul(A, L)
    print(label, "closing states by k from 0:", traces,
          "next power equals power:", seen.get(A))

powers("control tiles L^k", tile, [])
for h in (1, 2, 3):
    for mark in (0, 1):
        horizontal = ["H"+str(mark)] * h
        powers(f"H{mark}^{h} V0^3 long, V0^2 short",
               horizontal + ["V0"]*3, horizontal + ["V0"]*2)
for v in (1, 2, 3):
    powers(f"H1^3 V0^{v} long, H1^2 short",
           ["H1"]*3 + ["V0"]*v, ["H1"]*2 + ["V0"]*v)
```
