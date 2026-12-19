```python
from collections import Counter, defaultdict
from math import gcd, isqrt
import numpy as np

# Extend k=d to u<=10000. Filter for a fourth hit anywhere in the
# union of eligible windows; configurations without one score exactly 3.
Ns = (70, 77)
placements = defaultdict(set)
for d in range(1, 7):
    for j in range(2*d-76, 77):
        if j not in (0, d, 2*d):
            g = gcd(j, d)
            placements[d//g, j//g].add(d)
ratios = sorted(placements)
den, num = np.array(ratios, dtype=np.int64).T
words = (len(ratios)+63)//64
tables = []
for p in (157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
          223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271):
    t = np.arange(p, dtype=np.int64)[:, None]
    qr = np.zeros(p, dtype=bool)
    qr[np.arange(p)**2 % p] = True
    # In projective coordinates t=u/v, x=2uv+v²-u², D=4uv(u²-v²).
    x = (2*t+1-t*t) % p
    D = 4*t*(t*t-1) % p
    good = np.zeros((p, 64*words), dtype=bool)
    good[:, :len(ratios)] = qr[((den*x)**2 + num*den*D) % p]
    assert good[0, :len(ratios)].all()  # infinity also passes: D=0
    table = np.packbits(good, axis=1, bitorder="little").view("<u8")
    residues = np.arange(10001, dtype=np.int32) % p
    inv = np.array([0]+[pow(i,-1,p) for i in range(1,p)], dtype=np.int32)
    tables.append((p, residues, inv[residues], table))

def hits(N, a, q):
    return [(i, isqrt(n)) for i in range(N)
            if (n := a+i*q) >= 0 and isqrt(n)**2 == n]

bench = {N: len(hits(N,1,24)) for N in Ns}
for low, high in ((2,1000), (1001,10000)):
    hist = {N: Counter() for N in Ns}
    best = {N: (3,None) for N in Ns}
    pairs = tested = found = flagged = 0
    for lo in range(low, high+1, 32):
        hi = min(lo+31, high)
        uu = np.arange(lo, hi+1, dtype=np.int32)[:, None]
        vv = np.arange(1, hi, dtype=np.int32)
        ii, jj = np.nonzero((vv < uu) & (2*uu*vv+vv*vv >= uu*uu)
                            & (np.gcd(uu,vv) == 1))
        U, V = ii+lo, jj+1
        pairs += len(U)
        for N in Ns:
            hist[N][3] += len(U)*sum(N-2*d for d in range(1,7))
        masks = None
        for h, (p, rem, inv, table) in enumerate(tables, 1):
            block = table[rem[U]*inv[V] % p]
            if masks is None:
                masks = block
            else:
                masks &= block
            if h in (9,12,16,19,22):
                ok = masks.any(axis=1)
                U, V, masks = U[ok], V[ok], masks[ok]

        configs = set()
        for row, col in zip(*np.nonzero(masks)):
            u, v = int(U[row]), int(V[row])
            x, D = 2*u*v+v*v-u*u, 4*u*v*(u*u-v*v)
            bits = int(masks[row,col])
            while bits:
                bit = bits & -bits
                bits -= bit
                b, n = ratios[64*int(col)+bit.bit_length()-1]
                tested += 1
                F = (b*x)**2 + n*b*D
                if F >= 0 and isqrt(F)**2 == F:
                    found += 1
                    configs.update((u,v,d) for d in placements[b,n])

        flagged += len(configs)
        for u,v,d in sorted(configs):
            x, y, Z = 2*u*v+v*v-u*u, u*u+v*v, u*u+2*u*v-v*v
            g = gcd(x,y,Z)
            x,y,Z = x//g,y//g,Z//g
            D = y*y-x*x
            h = d//gcd(d,D)
            m = next(j for j in range(1,h+1) if j*j % h == 0)
            a,q = (m*x)**2, m*m*D//d
            assert a+d*q == (m*y)**2 and a+2*d*q == (m*Z)**2
            L = 76-2*d
            base = a-L*q
            bit = [n >= 0 and isqrt(n)**2 == n
                   for n in range(base,base+(77+L)*q,q)]
            assert sum(bit) >= 4
            pref = [0]
            for z in bit:
                pref.append(pref[-1]+z)
            for N in Ns:
                slack = N-1-2*d
                hist[N][3] -= slack+1
                for off in range(L-slack,L+1):
                    count = pref[off+N]-pref[off]
                    hist[N][count] += 1
                    if count > best[N][0]:
                        A = base+off*q
                        cert = hits(N,A,q)
                        assert len(cert) == count
                        best[N] = count,(N,A,q,cert,(u,v,d,d))
                        if count > bench[N]:
                            print("COUNTEREXAMPLE",best[N],flush=True)
        if (lo-low)//32 % 64 == 63:
            print("through u",hi,"fourth-hit configurations",flagged,flush=True)

    print("u range",(low,high),"admissible coprime pairs",pairs,
          "extra offset ratios",len(ratios),"exact fourth-hit tests",tested,
          "successful (u,v,ratio)",found,"flagged (u,v,d)",flagged)
    if high == 1000:
        assert pairs == 178188
        assert [hist[70][i] for i in range(3,14)] == [
            67322304,29317,1477,600,551,355,201,117,67,47,28]
        assert [hist[77][i] for i in range(3,15)] == [
            74798765,35939,1805,721,662,443,262,148,98,67,35,15]
    for N in Ns:
        assert sum(hist[N].values()) == pairs*sum(N-2*d for d in range(1,7))
        print("N",N,"shared configurations",6*pairs,"window incidences by hits",
              sorted(hist[N].items()),"best",best[N],flush=True)
```
