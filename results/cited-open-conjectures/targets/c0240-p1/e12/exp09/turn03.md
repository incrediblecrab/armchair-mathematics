```python
import numpy as np
from itertools import permutations
from functools import lru_cache

L = (0, 1, 3)
lines = [tuple(tuple((i+s*j) % 7 for j in L) for i in range(7)) for s in (1, -1)]

def weights(m, F, a, b, d):
    n = 7*m
    U = (1 << n)-1
    D = [k for k in range(n) if k % m in F or
         (k % m == a and k % 7 in L) or (k % m == b and (d-k) % 7 in L)]
    w = {U: 1}
    for x in D:
        p = sum(1 << ((x-z) % n) for z in D)
        v = w.copy()
        for M,c in w.items():
            z = M & p
            v[z] = v.get(z, 0) + c
        w = v
    assert sum(w.values()) == 1 << len(D)
    allw = {}
    for M,c in w.items():
        if M not in allw:
            z = M
            while z not in allw:
                allw[z] = c
                z = ((z << 1) & U) | (z >> (n-1))
            assert z == M
        assert allw[M] == c
    assert sum(z.bit_count()*c for z,c in allw.items()) == n*(1 << len(D))
    keys = [z for z in allw if not z & 1]
    return w[1], np.array(keys, dtype=np.uint64), np.fromiter((allw[z] for z in keys), np.int64)

def sweep(m, F):
    q = 4 if m == 5 else 3
    Q = q**7
    V = np.arange(Q)
    digits = [(V // q**i) % q for i in range(7)]
    look = [[int.from_bytes(np.packbits(((r >> di) & 1).astype(np.uint8),
                                       bitorder='little').tobytes(), 'little')
             for r in range(1 << q)] for di in digits]
    bit = [[np.uint64(1 << next(k for k in range(7*m) if k % 7 == i and k % m == h))
            for h in range(m)] for i in range(7)]
    pars = ([(2,4,d) for d in range(7)] if m == 5 else
            [(a,b,d) for a,b in permutations(sorted(set(range(m))-set(F)),2) for d in range(7)])

    @lru_cache(maxsize=1024)
    def success(sig, si):
        t = [look[i][(sig >> (q*i)) & ((1 << q)-1)] for i in range(7)]
        ok = 0
        for i,j,k in lines[si]:
            ok |= t[i] & t[j] & t[k]
        return np.unpackbits(np.frombuffer(ok.to_bytes((Q+7)//8, 'little'), dtype=np.uint8),
                             bitorder='little', count=Q).view(np.bool_)

    low, high, gap = None, None, None
    tested = zero = sumW = 0
    for a,b,d in pars:
        private,M,A = weights(m,F,a,b,d)
        v = [[(M & z) != 0 for z in r] for r in bit]
        options = []
        for i in range(7):
            r = []
            if m == 5:
                for h in (0,1):
                    x,y,z = v[i][h],v[(i+1)%7][h],v[i][h+1]
                    r.extend((x, (x&y)|(x&z)|(y&z)))
            else:
                for c in range(3):
                    x,y,z = v[i][c],v[i][c+3],v[i][c+6]
                    r.append((x&y)|(x&z)|(y&z))
            options.append(r)
        sig = sum(z.astype(np.uint32) << (q*i+j)
                  for i,r in enumerate(options) for j,z in enumerate(r))
        active = [np.logical_or.reduce(r) for r in options]
        for si,ls in enumerate(lines):
            eligible = np.logical_or.reduce([active[i]&active[j]&active[k] for i,j,k in ls])
            ss, inv = np.unique(sig[eligible], return_inverse=True)
            count = np.zeros(len(ss),dtype=np.int64)
            np.add.at(count, inv, A[eligible])
            W = np.zeros(Q,dtype=np.int64)
            for s,c in zip(ss,count):
                np.add(W, c, out=W, where=success(int(s),si))
            assert W.max() <= A[eligible].sum() < private
            for arg in {int(W.argmin()), int(W.argmax())}:
                choices = tuple((arg//q**i)%q for i in range(7))
                sites = [r[j] for r,j in zip(options,choices)]
                selected = np.logical_or.reduce([sites[i]&sites[j]&sites[k] for i,j,k in ls])
                val = int(A[selected].sum())
                assert val == W[arg]
                rec = (val,(a,b,d),(1,-1)[si],choices,private,int(selected.sum()))
                if low is None or rec < low: low = rec
                if high is None or rec[0] > high[0]: high = rec
                if gap is None or private-val < gap[0]: gap = (private-val,rec)
            tested += Q
            zero += int(np.count_nonzero(W == 0))
            sumW += int(W.sum())
    print("m,F", m,F, "blocks",len(pars),"patterns including both orientations",tested,
          "zero-outside",zero,"sum-outside",sumW,flush=True)
    print("records: W,(a,b,delta),sign,site choices,private,outsider mask classes",
          "\nmin",low,"\nmax",high,"\nmin(private-W)",gap,flush=True)

for m,F in [(5,(0,1)),(9,(0,1,3)),(9,(0,3,6))]:
    sweep(m,F)
```
