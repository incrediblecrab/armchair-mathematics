```python
from math import comb, prod
import numpy as np
import sympy as sp

x = sp.Symbol("x")
schedules = {"A": (12, 5, 10, 3), "B": (12, 5, 3, 10)}  # block 1 is the low bit

def capacities(schedule):
    f = []
    for mask in range(64):
        J, C = mask & 15, mask >> 4
        b, c = J.bit_count(), C.bit_count()
        V = 4 if J == schedule[C] else (0, 2, 3, 4, 4)[b]
        f.append(V + (2-c)*b + (0, 5, 9)[c])
    mono = [f[a | (1 << i)] - f[a] for a in range(64)
            for i in range(6) if not a & (1 << i)]
    sub = [f[a] + f[b] - f[a & b] - f[a | b]
           for a in range(64) for b in range(64)]
    assert f[0] == 0 and f[63] == 13 and min(mono) >= 0 and min(sub) >= 0
    print("capacity check:", len(mono), "covers,", len(sub),
          "ordered submodularity inequalities; minimum slacks", min(mono), min(sub))
    return f

def sturm_certificate(h):
    p = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
    while p.TC() == 0:
        p = p.exquo(sp.Poly(x, x, domain=sp.ZZ))
    q = p.sqf_part()
    seq = [q, q.diff().primitive()[1]]
    while seq[-1].degree() > 0:
        b = seq[-1]
        # Positive-leading divisor makes prem a positive multiple of the
        # ordinary remainder; replacing b by -b does not change that remainder.
        c = -seq[-2].prem(b if b.LC() > 0 else -b)
        assert not c.is_zero
        seq.append(c.primitive()[1])
    def variations(values):
        signs = [v > 0 for v in map(int, values) if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (q.degree(),
            variations(p.LC()*(-1)**p.degree() for p in seq),
            variations(p.TC() for p in seq))

def compute(f, n, k):
    # Adding k to every nonempty-mask capacity gives min(|v|,R(v)+k).
    g = [0] + [a+k for a in f[1:]]
    # Once a block reaches its singleton capacity, further clones cannot
    # increase rank. No intermediate occupancy from there to full is flat.
    m = tuple(min(n[i], g[1 << i]) for i in range(6))
    shape = tuple(a+1 for a in m)
    u = np.ogrid[tuple(slice(0, z) for z in shape)]
    rk = sum(u).copy()
    full = np.zeros(shape, dtype=np.uint8)
    for i in range(6):
        full |= ((u[i] == m[i]).astype(np.uint8) << i)
    def bound(D):
        return g[D] + sum(u[i] for i in range(6) if not D & (1 << i))
    for D in range(1, 64):
        np.minimum(rk, bound(D), out=rk)
    flat = np.ones(shape, dtype=bool)
    for D in range(1, 64):
        # An available increment fails to raise rank iff some minimizing
        # mask contains its block.
        flat &= (rk != bound(D)) | ((full & D) == D)
    r = int(rk.flat[-1])
    groups = [np.flatnonzero((flat & (rk == j)).ravel()) for j in range(r+1)]
    assert r == 13+k and groups[0].tolist() == [0] and groups[r].tolist() == [rk.size-1]

    # Integer Kronecker evaluation. In the chain expansion of A^{-1}Z(-x),
    # each maximal chain supports at most 2^r subchains, each of coefficient
    # norm at most 2^r. There are at most |E|^r maximal chains.
    bits = r*(4*sum(n)).bit_length() + 2
    B = 1 << bits
    weight = [(-1)**d * ((B**(d+1)-1)//(B-1)) for d in range(r+1)]
    p = np.zeros(rk.size, dtype=object)
    for j, I in enumerate(groups):
        p[I] = (-B)**(r-j)

    for j in range(r, 0, -1):
        z = np.zeros(shape, dtype=object)
        z.ravel()[groups[j]] = p[groups[j]]
        # Six one-dimensional binomial transforms implement N_vw. The
        # final index means the entire actual block, with multiplicity one.
        for axis, last in enumerate(m):
            a = np.moveaxis(z, axis, 0)
            for lo in range(last):
                a[lo] += a[last]
                for hi in range(lo+1, last):
                    a[lo] += comb(n[axis]-lo, hi-lo)*a[hi]
        zz = z.ravel()
        for i in range(j):
            I = groups[i]
            p[I] -= weight[j-i]*zz[I]

    value = int(p[0])
    h = []
    for _ in range(r):
        value, c = divmod(value, B)
        if c > B//2:
            value, c = value+1, c-B
        h.append(c)
    assert value == 0 and h == h[::-1] and min(h) > 0

    # Independent constant-term check: sum (-1)^|S| over spanning subsets.
    signed_counts = np.ones(shape, dtype=object)
    flat_counts = np.ones(shape, dtype=object)
    for i, last in enumerate(m):
        dims = [1]*6
        dims[i] = last+1
        signed = [(-1)**a*comb(n[i], a) for a in range(last)]
        signed.append((-1)**last*comb(n[i]-1, last-1))
        actual = [comb(n[i], a) for a in range(last)] + [1]
        signed_counts *= np.array(signed, dtype=object).reshape(dims)
        flat_counts *= np.array(actual, dtype=object).reshape(dims)
    assert h[0] == (-1)**r * sum(signed_counts[rk == r])
    return int(flat.sum()), int(sum(flat_counts[flat])), h, sturm_certificate(h)

F = {name: capacities(schedule) for name, schedule in schedules.items()}
print("schedule (n5,n6) k flat_types labelled_flats ascending_H_through_middle "
      "(squarefree_degree,V(-inf),V(0))")
for controls in [(5, 5), (6, 11), (11, 6)]:
    for name in schedules:
        for k in (0, 1, 2):
            types, flats, h, cert = compute(F[name], (4, 4, 4, 4, *controls), k)
            print(name, controls, k, types, flats, h[:(len(h)+1)//2], cert, flush=True)
            if cert[1]-cert[2] < cert[0]:
                print("COUNTEREXAMPLE:", name, schedules[name], controls, k, h, cert, flush=True)
```
