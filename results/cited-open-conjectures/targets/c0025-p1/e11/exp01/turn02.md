```python
from collections import Counter
from fractions import Fraction
import numpy as np

def unpack(c, q, n):
    c = np.asarray(c, dtype=np.int32)
    a = np.empty((len(c), n), dtype=np.int16)
    for j in range(n):
        c, a[:, j] = np.divmod(c, q)
    return a

def dual(a):
    # Cofactor matrix, equal to inverse transpose when det(a)=1.
    x, y, z = a[:, 0], a[:, 1], a[:, 2]
    return np.stack((np.cross(y, z), np.cross(z, x), np.cross(x, y)), axis=1)

def kernel(m, q):
    a = m.copy() % q
    piv = []
    for j in range(a.shape[1]):
        i = len(piv)
        nz = np.flatnonzero(a[i:, j])
        if not len(nz):
            continue
        k = i + nz[0]
        a[[i, k]] = a[[k, i]]
        a[i] = a[i] * pow(int(a[i, j]), -1, q) % q
        col = a[:, j].copy()
        col[i] = 0
        a = (a - col[:, None] * a[i]) % q
        piv.append(j)
    free = sorted(set(range(a.shape[1])) - set(piv))
    b = np.zeros((len(free), a.shape[1]), dtype=np.int16)
    b[:, free] = np.eye(len(free), dtype=np.int16)
    b[:, piv] = -a[:len(piv), free].T % q
    return b

def fixed(a, outer, q):
    b = dual(a[None])[0] % q
    h = np.zeros((7, 7), dtype=np.int16)
    if outer:
        h[0, 0], h[1:4, 4:], h[4:, 1:4] = -1, -a, -b
    else:
        h[0, 0], h[1:4, 1:4], h[4:, 4:] = 1, a, b
    counts = []
    for sign in (1, -1):
        basis = kernel(h - sign*np.eye(7, dtype=np.int16), q)
        hits = 0
        for start in range(0, q**len(basis), 50000):
            coeff = unpack(np.arange(start, min(start+50000, q**len(basis))), q, len(basis))
            v = coeff @ basis % q
            norm = (v[:, 0]**2 + (v[:, 1:4]*v[:, 4:]).sum(axis=1)) % q
            hits += int(np.count_nonzero(norm == 1))
        assert hits % 2 == 0
        counts.append(hits//2)
    return tuple(counts)

def split(q):
    weight = np.array([q**j for j in range(9)], dtype=np.int32)
    def pack(a):
        return a.reshape(-1, 9) @ weight
    def mats(keys):
        return unpack(keys, q, 9).reshape(-1, 3, 3)

    # Dense address space, one bit of information per ternary matrix.
    # Only the determinant-one addresses may be visited.
    sl = np.empty(q**9, dtype=bool)
    for i in range(0, len(sl), 100000):
        stop = min(i+100000, len(sl))
        a = mats(np.arange(i, stop))
        sl[i:stop] = (np.cross(a[:, 0], a[:, 1])*a[:, 2]).sum(axis=1) % q == 1
    order = q**3*(q**3-1)*(q**2-1)
    assert np.count_nonzero(sl) == order
    s = np.eye(3, dtype=np.int16)
    s[0, 1] = 1
    si = s.copy()
    si[0, 1] = -1
    # S=I+E12 and the coordinate 3-cycle generate SL3 over a prime field:
    # conjugation and commutators give every elementary transvection.
    rows = Counter()
    hist = Counter()
    for outer in (False, True):
        available = sl.copy()
        remaining = order
        cursor = 0
        while remaining:
            cursor += int(np.argmax(available[cursor:]))
            assert available[cursor]
            rep = mats([cursor])[0]
            fp, fm = fixed(rep, outer, q)
            frontier = np.array([cursor], dtype=np.int32)
            available[cursor] = False
            size = 1
            while len(frontier):
                nxt = []
                for i in range(0, len(frontier), 40000):
                    a = mats(frontier[i:i+40000])
                    for j in range(2 if outer else 3):
                        if j == 0:
                            img = (s @ a @ (s.T if outer else si)) % q
                        elif j == 1:
                            img = np.roll(a, (1, 1), axis=(1, 2))
                        else:
                            img = dual(a) % q
                        keys = pack(img)
                        fresh = keys[available[keys]]
                        if len(fresh):
                            available[fresh] = False
                            nxt.append(fresh)
                if not nxt:
                    break
                frontier = np.concatenate(nxt)
                size += len(frontier)
            # For an outer element A*T, T-conjugation sends A to A^-T;
            # this is already obtained by congruence with S=A^-1.
            remaining -= size
            assert remaining >= 0 and (2*order) % size == 0 and fp+fm > 0
            rows[(int(outer), size, fp, fm)] += 1
            hist[fp+fm] += size
    degree = q**3*(q**3+1)//2
    assert hist[degree] == 1 and sum(hist.values()) == 2*order
    delta = 1 - sum(Fraction(c, 2*order*f) for f, c in hist.items())
    assert (delta*degree*2*order).denominator == 1
    assert sum(f*c for f, c in hist.items()) % (2*order) == 0
    if q == 3:
        assert delta == Fraction(2447, 4536)
    print("SL:2 q", q, "degree", degree, "|H|", 2*order, "H-classes", sum(rows.values()))
    print("(outer, class size, +fixed, -fixed): multiplicity", sorted(rows.items()))
    print("fixed lines: stabilizer elements", sorted(hist.items()))
    print("delta", delta, "excess", delta-Fraction(89, 325), flush=True)

for q in (3, 5, 7):
    split(q)
```
