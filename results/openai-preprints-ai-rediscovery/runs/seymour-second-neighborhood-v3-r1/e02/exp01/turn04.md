```python
from itertools import product

# Two cyclically translated layers. Only the c-layer is required to be bad.
# Test whether the marked-cycle matching obstruction survives even after
# requiring incomparable outneighborhoods and a marked predecessor everywhere.
def run(k):
    full = (1 << k) - 1
    def rot(m, i):
        return ((m << i) | (m >> (k-i))) & full
    def neg(m):
        return sum(1 << ((-j) % k) for j in range(k) if m >> j & 1)
    def bits(m):
        while m:
            a = m & -m
            yield a.bit_length()-1
            m ^= a
    ins = [m for m in range(0, 1 << k, 2) if not (neg(m) & m)]
    rotors = [[rot(m, i) for i in range(k)] for m in range(full+1)]
    checked = 0
    survivors = 0
    best = None
    for cc, ca in product(ins, range(1,1 << k)):
        if not cc & 2:
            continue
        F = cc | ca << k
        d = F.bit_count()
        Crows = [a | b << k for a,b in zip(rotors[cc], rotors[ca])]
        if len(set(Crows)) < k:
            continue
        acmask = full ^ neg(ca)
        ac = acmask
        while True:
            for aa in ins:
                if not (aa or ac):
                    continue
                Arows = [a | b << k for a,b in zip(rotors[ac], rotors[aa])]
                rows = Crows + Arows
                if any(x != y and x & y == x for x in (rows[0],rows[k]) for y in rows):
                    continue
                checked += 1
                def closed(U):
                    t = U
                    for j in bits(U):
                        t |= rows[j]
                    return t
                R = closed(F)
                if R.bit_count() != 2*d-1:
                    continue
                S = R & ~F
                marks = sum(1 << j for j in bits(F) if S & ~closed(F ^ (1 << j)) == 0)
                if not (marks & 2 and marks >> k):
                    continue
                # Check that c_0 -> c_1 lies on a shortest marked cycle of
                # length k: no other marked c-target, and a-vertices are good.
                if marks & full != 2:
                    continue
                A = rows[k]
                if closed(A).bit_count() < 2*A.bit_count():
                    continue
                U = (F-1) & F
                tight = []
                while U:
                    n = closed(U).bit_count()
                    if n < 2*U.bit_count():
                        break
                    if n == 2*U.bit_count():
                        tight.append(U)
                    U = (U-1) & F
                if U:
                    continue
                survivors += 1
                # For F minus c_1, Hall survives removal of y exactly when
                # y belongs to no closed range of a tight subset avoiding c_1.
                forced = 0
                for U in tight:
                    if not U & 2:
                        forced |= closed(U)
                free = R & ~forced
                score = (free == R, free.bit_count(), -d)
                if best is None or score > best[0]:
                    best = (score, tuple(map(tuple,map(bits,(F,A,marks,S,free)))))
            if not ac:
                break
            ac = (ac-1) & acmask
    print(f"k={k}: screened={checked}, survivors={survivors}, best={best}", flush=True)

for k in range(3,8):
    run(k)
```
