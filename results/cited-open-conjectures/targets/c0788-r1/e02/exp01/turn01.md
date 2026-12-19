```python
import itertools
import math
import shutil
import time
import numpy as np

start = time.monotonic()
deadline = start + 265

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def group(h):
    full = (1 << (9*h)) - 1
    rows = sum(1 << (9*y) for y in range(h))
    low = [((1 << (9-x)) - 1)*rows for x in range(9)]
    high = [full ^ a for a in low]
    neg = [(-p % 9) + 9*(-(p//9) % h) for p in range(9*h)]
    def shift(s, p):
        x, y = p % 9, 9*(p//9)
        v = ((s & low[x]) << x) | ((s & high[x]) >> (9-x))
        return ((v << y) & full) | (v >> (9*h-y))
    def add(D, p):
        # D[j] represents minus the exact j-point sums.
        E = D.copy()
        q = neg[p]
        for j in range(8, 0, -1):
            E[j] |= shift(E[j-1], q)
        return E
    def sums(points):
        D = [1] + [0]*8
        for p in points:
            D = add(D, p)
        return D
    return full, neg, shift, add, sums

def certificate(points):
    xy = sorted((p % 9, p//9) for p in points)
    assert len(set(xy)) == len(xy) == 17
    total = zero = 0
    for U in itertools.combinations(xy, 9):
        total += 1
        zero += (sum(x for x,y in U)%9 == sum(y for x,y in U)%9 == 0)
    print("CANDIDATE", xy, "nine-subsets", total, "zero", zero, flush=True)
    assert total == 24310 and zero == 0
    raise SystemExit

F3, neg3, shift3, add3, sums3 = group(3)
F9, neg9, shift9, add9, sums9 = group(9)
for h, sh in [(3, shift3), (9, shift9)]:
    for p in range(9*h):
        for q in range(9*h):
            r = (p%9 + q%9)%9 + 9*((p//9 + q//9)%h)
            assert sh(1 << p, q) == 1 << r

# In the strip write (x,3z) as x+9z. Generate its full induced
# affine group. Every map below extends to an ambient affine map.
params = np.array(list(itertools.product(
    (1,2,4,5,7,8), range(3), range(3), (1,2), range(9), range(3)
)), dtype=np.int32).T
a,b,d,e,c,f = params
lut = np.zeros((3,512,len(a)), dtype=np.uint32)
for z in range(3):
    for x in range(9):
        dest = (a*x + 3*b*z + c)%9 + 9*((d*x + e*z + f)%3)
        v = np.left_shift(np.uint32(1), dest.astype(np.uint32))
        lut[z,1<<x:2<<x] = lut[z,0:1<<x] | v
assert len(a) == 2916

def images(m):
    return lut[0,m&511] | lut[1,(m>>9)&511] | lut[2,m>>18]

def lift(p):
    return p%9 + 27*(p//9)

# A strip set meeting two different x residues modulo 3 contains
# an ordered pair that can be sent to 0,1. Enumerate all such
# zero-nine-free orbits, not just those attaining the target.
levels = {}
current = [3]
size = 2
print("compiler", shutil.which("c++") or shutil.which("g++"), flush=True)
while current:
    levels[size] = current
    seen, following = set(), []
    labelled = 0
    for m in current:
        im = images(m)
        stab = int(np.count_nonzero(im == m))
        assert stab and 2916 % stab == 0
        labelled += 2916//stab
        D = sums3(bits(m))
        for p in bits(F3 & ~m & ~D[8]):
            n = m | (1 << p)
            if n in seen:
                continue
            if size+1 == 17:
                certificate([lift(v) for v in bits(n)])
            im = images(n)
            seen.update(im[(im & 3) == 3].tolist())
            following.append(n)
    # Sets entirely in one mod-3 point cell: the full cell sums to 0.
    single_cell = 3*math.comb(9,size) if size < 9 else 0
    print("strip size", size, "primitive-pair orbits", len(current),
          "all labelled zero-nine-free sets", labelled+single_cell, flush=True)
    if size < 9:
        assert labelled+single_cell == math.comb(27,size)
    current = following
    size += 1
print("STRIP EXHAUSTED; maximum size", max(levels),
      "elapsed", round(time.monotonic()-start,2), flush=True)

# Positive control for reaching the 16-core extension test.
control = [x+9*y for y in (0,1) for x in range(1,9)]
cm = sum(1<<p for p in control)
C = sums9(control)
assert not any((sum(p%9 for p in u)%9, sum(p//9 for p in u)%9) == (0,0)
               for u in itertools.combinations(control,9))
print("two-row 16-core: outside", (F9 ^ cm).bit_count(),
      "allowed extensions", (F9 & ~cm & ~C[8]).bit_count(), flush=True)

# For the noncollinear case fix a richest preimage of a mod-3 line.
# It has t>=6 and contains a primitive pair: otherwise a line from
# its single occupied cell to any outside point would be richer.
lines = []
for ax,ay in ((1,0),(0,1),(1,1),(1,2)):
    for h in range(3):
        lines.append(sum(1<<p for p in range(81)
                         if (ax*(p%9)+ay*(p//9))%3 == h))
outside_cells = [(x,y) for y in (1,2) for x in range(3)]
nodes = reached16 = colorcuts = 0

def dfs(m, P, D, left, cap):
    global nodes, reached16, colorcuts
    nodes += 1
    if not nodes % 512 and time.monotonic() >= deadline:
        raise TimeoutError
    if left == 1:
        reached16 += 1
        # Test all 65 outsiders, including those omitted by branch ordering.
        ext = F9 & ~m & ~D[8]
        if ext:
            certificate([*bits(m), next(bits(ext))])
        return
    P &= ~D[8]
    if P.bit_count() < left:
        return
    for line in lines:
        if (m & line).bit_count() >= cap:
            P &= ~line
    if P.bit_count() < left:
        return
    adj = {}
    for p in bits(P):
        adj[p] = P & ~(1<<p) & ~shift9(D[7], neg9[p])
    rem, order, colors = P, [], 0
    while rem:
        colors += 1
        independent = rem
        while independent:
            bit = independent & -independent
            p = bit.bit_length()-1
            order.append((p,colors))
            rem ^= bit
            independent &= ~bit & ~adj[p]
    for p, bound in reversed(order):
        if bound < left:
            colorcuts += 1
            return
        bit = 1 << p
        P ^= bit
        child = P & adj[p]
        if child.bit_count() >= left-1:
            dfs(m | bit, child, add9(D,p), left-1, cap)

# The kernel fixing the entire strip pointwise contains
# (x,y)->(x+3uy,y+3vy); it is transitive on the nine lifts of
# each outside cell. Anchor the first occupied outside cell.
# Then an invertible shear/scaling sends its anchor to (0,1),
# keeping the strip pair (0,0),(1,0) fixed.
try:
    for t in range(max(levels),5,-1):
        bases = levels[t]
        done = 0
        for i,s in enumerate(bases):
            raw = [lift(p) for p in bits(s)]
            for j,(rx,ry) in enumerate(outside_cells):
                if time.monotonic() >= deadline:
                    raise TimeoutError
                inv = pow(ry,-1,9)
                def normalize(p):
                    x,y = p%9,p//9
                    return (x-rx*inv*y)%9 + 9*((inv*y)%9)
                base = [normalize(p) for p in raw]
                assert 0 in base and 1 in base and normalize(rx+9*ry)==9
                D = sums9(base)
                if not (D[8] & (1<<9)):
                    m = sum(1<<p for p in base) | (1<<9)
                    if all((m & line).bit_count() <= t for line in lines):
                        allowed = set(outside_cells[j:])
                        P = sum(1<<normalize(p) for p in range(81)
                                if (p%3,(p//9)%3) in allowed) & ~m
                        if t+1 == 17:
                            certificate([*bits(m)])
                        dfs(m,P,add9(D,9),16-t,t)
                done += 1
        print("normalized richest-strip size EXHAUSTED", t,
              "root cases", done, "cumulative nodes", nodes,
              "16-cores reached", reached16, "color cuts", colorcuts,
              "elapsed", round(time.monotonic()-start,2), flush=True)
    print("NORMALIZED TRIPLE EXHAUSTED; NO EXTENSION", flush=True)
except TimeoutError:
    print("OPEN richest-strip size", t, "completed roots", done, "/", 6*len(bases),
          "first unfinished (base index, strip mask, anchor cell)", (i,s,(rx,ry)),
          "smaller sizes down to 6 also open",
          "nodes", nodes, "16-cores reached", reached16, "color cuts", colorcuts,
          flush=True)
```
