```python
from itertools import product, combinations
import numpy as np

# Is the union choice genuinely adaptive in the two homogeneous sign cases?
# Check fixed splits at ALL sizes, then try to shrink the negative-column-6 menu.
mag = np.array(list(product((1, 2, 3), repeat=10)), dtype=np.int16)
sign = np.array([-1 if c == "-" else 1 for c in "--++-++-+-"], dtype=np.int16)
N, full = len(mag), 1023
ALL = (1 << N) - 1
owns = ((np.arange(1024)[:, None] >> np.arange(10)) & 1).astype(bool)
sub = [np.flatnonzero((np.arange(1024) & (full ^ s)) == 0) for s in range(1024)]
X = np.concatenate(sub)
Y = np.concatenate([s ^ a for s, a in enumerate(sub)])
starts = np.cumsum([0] + [len(a) for a in sub[:-1]])

def experiment(flip):
    rows = mag * sign
    if flip:
        rows[:, 5] *= -1
    F = np.empty((N, 1024), dtype=bool)
    for lo in range(0, N, 256):
        r = rows[lo:lo+256]
        h = np.zeros((len(r), 1024), dtype=np.int16)
        repair = h.copy()
        ok = np.ones_like(h, dtype=bool)
        total = r.cumsum(axis=1, dtype=np.int16)
        for t in range(10):
            q = r[:, t:t+1]
            h += q * owns[:, t]
            np.maximum(repair, np.where(owns[:, t], -q, q), out=repair)
            ok &= 4*(h + repair) >= total[:, t:t+1]
        F[lo:lo+len(r)] = ok

    col = [int.from_bytes(b.tobytes(), "little")
           for b in np.packbits(F.T, axis=1, bitorder="little")]
    levels = {10: F}
    for d in reversed(range(10)):
        levels[d] = levels[d+1].reshape(3**d, 3, 1024).all(axis=1)
    def support(i, j):
        return np.logical_or.reduceat(F[i, X] & F[j, Y], starts)

    def witness(menu):
        # Return two actual row indices failing every union in menu, or None.
        x = np.concatenate([sub[s] for s in menu])
        y = np.concatenate([s ^ sub[s] for s in menu])
        def cover(ids):
            z = 0
            for k in ids:
                z |= col[k]
                if z == ALL:
                    break
            return z
        stack, checked = [(0, 0)], set()
        while stack:
            d, g = stack.pop()
            missing = ALL ^ cover(y[levels[d][g, x]])
            if missing:
                j = (missing & -missing).bit_length() - 1
                if j not in checked:
                    bad = ALL ^ cover(x[F[j, y]])
                    if bad:
                        i = (bad & -bad).bit_length() - 1
                        assert not support(i, j)[list(menu)].any()
                        return i, j
                    checked.add(j)
                assert d < 10
                stack.extend((d+1, 3*g+k) for k in (2, 1, 0))
        return None

    # A bad pair can be placed on either side. Each such pair prunes all
    # fixed splits for which it cannot realize one of the two required unions.
    pending = np.arange(512)
    fixed, obstacles = [], []
    while len(pending):
        s = int(pending[0])
        ij = witness([s])
        if ij is None:
            ij = witness([full ^ s])
        if ij is None:
            fixed.append(s)
            pending = pending[1:]
        else:
            u = support(*ij)
            pending = pending[u[pending] & u[full ^ pending]]
            obstacles.append((ij, len(pending)))
    print("column 6", "-" if flip else "+", "universal fixed splits up to exchange", fixed,
          "fixed-split obstruction pairs and remaining counts", obstacles, flush=True)
    if fixed:
        return

    if not flip:
        assert all(witness([s]) is None for s in (245, 426))
        assert witness([full ^ 245, full ^ 426]) is None
        print("minimum adaptive left-union menu size 2, example [245,426]", flush=True)
        return

    def universal(s):
        w = len(sub[s])
        b = np.packbits(F[:, sub[s]], axis=1, bitorder="little")
        p = np.unique(np.ascontiguousarray(b).view(f"<u{w//8}"))
        mins = []
        while p.size:
            v = p[0]
            mins.append(int(v))
            p = p[(p & v) != v]
        rev = [int(f"{v:0{w}b}"[::-1], 2) for v in mins]
        return all(v & z for v in mins for z in rev)

    preferred = [542, 709, 713, 572]
    U = preferred + [s for s in range(1024) if s not in preferred
                     and 4 <= s.bit_count() <= 6 and universal(s)]
    assert all(universal(s) for s in preferred) and len(U) == 261
    menus = np.array(list(combinations(U, 2)))
    failures = 0
    while len(menus):
        a, b = map(int, menus[0])
        ij = witness([full ^ a, full ^ b])
        if ij is None:
            print("minimum adaptive left-union menu size 2, example", [a, b],
                  "complements", [full ^ a, full ^ b],
                  "obstruction pairs used during menu search", failures, flush=True)
            return
        u = support(*ij)
        menus = menus[u[full ^ menus].any(axis=1)]
        failures += 1
    print("no two-union menu among the 261 universal size-4/5/6 unions;",
          "obstruction pairs used", failures, flush=True)
    for menu in combinations(preferred, 3):
        if witness([full ^ s for s in menu]) is None:
            print("verified three-union menu", menu)
            return
    assert witness([full ^ s for s in preferred]) is None
    print("verified four-union menu; none of its three-union submenus suffices")

for flip in (False, True):
    experiment(flip)
```
