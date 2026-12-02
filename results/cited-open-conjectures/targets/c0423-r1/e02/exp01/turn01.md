```python
from math import isqrt, prod
from fractions import Fraction
from sympy import factorint, isprime, primerange
from sympy.ntheory.modular import crt

def valuation(m, q):
    e = 0
    while m % q == 0:
        m //= q
        e += 1
    return e

def count(t, ram, unram):
    W = isqrt(t) // 5
    blocked = bytearray(W + 1)
    for q in ram:
        # v_q(t)=1, so precisely the multiples of q are blocked.
        blocked[::q] = b'\x01' * (W // q + 1)
    for q in unram:
        a = pow(5, -1, q)
        for root in (a, q-a):
            for w in range(root, W + 1, q):
                if not blocked[w] and valuation(t - 25*w*w, q) % 2:
                    blocked[w] = 1

    survivors = blocked.count(0)
    hits = rf = 0
    first = None
    for w, skip in enumerate(blocked):
        if skip:
            continue
        m = t - 25*w*w
        assert m > 0
        fac = factorint(m)
        if any(q % 4 == 3 and e % 2 for q, e in fac.items()):
            continue
        hits += 1
        if first is None:
            first = w
        rf += (4 if w == 0 else 8) * prod(e+1 for q, e in fac.items() if q % 4 == 1)

    if rf == 0:
        cert = []
        for w in range(W + 1):
            m = t - 25*w*w
            q = min(q for q, e in factorint(m).items() if q % 4 == 3 and e % 2)
            assert isprime(q) and valuation(m, q) % 2
            cert.append(q)
        print("GAP: n,t,W,blocking primes indexed by w =", (t-2)//20, t, W, cert, flush=True)
        raise SystemExit
    assert first > 0
    return W, survivors, hits, rf, first

def witness(t, w):
    m = t - 25*w*w
    for u in range(isqrt(m//2) + 1):
        v = isqrt(m-u*u)
        if v*v != m-u*u:
            continue
        if u % 2 == 0:
            u, v = v, u
        if u % 5 != 1:
            u = -u
        if v % 5 != 1:
            v = -v
        x, y, z = (u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10
        n = (t-2)//20
        assert (10*x+1, 5*(y+z)+1, y-z) == (u,v,w)
        assert x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2 == n
        return n, (x,y,z), (u,v,w)
    raise AssertionError("positive two-square count without a witness")

rows = []
print("y d cases [n_min,n_max] local_survivors/all_w predicted_density successful_w min_rf max_first_w")
for y, K in ((7,32), (11,32), (19,32), (23,24), (31,16), (43,3)):
    for d in (1,11,21):
        ram = tuple(factorint(d))
        unram = tuple(q for q in primerange(3,y+1) if q % 4 == 3 and d % q)
        rho = prod((Fraction(q-1,q) for q in ram), start=Fraction(1))
        rho *= prod(Fraction(q-1,q+1) for q in unram)
        a, step = map(int, crt([40,*unram],
                               [11*pow(d,-1,40)%40, *(pow(2*d,-1,q) for q in unram)]))
        lo = max(y, 11, 10_000_001//d)
        p = lo + 1 + (a-lo-1) % step
        cell = []
        while len(cell) < K:
            if isprime(p):
                t = 2*d*p
                assert t % 80 == 22 and (t-2)//20 > 1_000_000
                assert all(t % q == 1 for q in unram)
                W, S, H, R, first = count(t, ram, unram)
                cell.append((y,d,p,t,W,S,H,R,first))
            p += step
        rows.extend(cell)
        total = sum(r[4]+1 for r in cell)
        print(y,d,K,[(cell[i][3]-2)//20 for i in (0,-1)],
              f"{sum(r[5] for r in cell)}/{total}",str(rho),sum(r[6] for r in cell),
              min(r[7] for r in cell),max(r[8] for r in cell),flush=True)

print("distinct t:", len({r[3] for r in rows}))
for label, row in (
    ("least r_f", min(rows,key=lambda r:(r[7],r[3]))),
    ("least fraction of w giving representations", min(rows,key=lambda r:Fraction(r[6],r[4]+1))),
    ("longest blocked prefix", max(rows,key=lambda r:r[8])),
):
    y,d,p,t,W,S,H,R,first = row
    print(label, "(y,d,p,t,W,local_survivors,successful_w,r_f,first_w) =", row,
          "(n,P-witness,f-witness) =", witness(t,first))
```
