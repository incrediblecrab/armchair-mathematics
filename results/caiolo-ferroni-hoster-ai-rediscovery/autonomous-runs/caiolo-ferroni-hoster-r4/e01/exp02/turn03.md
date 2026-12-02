```python
from itertools import product, combinations_with_replacement
from functools import cache
from math import comb
import numpy as np

def newton(A):
    for axis in range(4):
        B = np.moveaxis(A, axis, 0)
        rows = []
        while len(B):
            rows.append(B[0].copy())
            B = B[1:] - B[:-1]
        A = np.moveaxis(np.stack(rows), 0, axis)
    return A

def check(target):
    f = []
    for I in range(16):
        s = I.bit_count()
        v = 0 if not I else 2 if s == 1 else 3 if s == 2 and I != 12 else 4
        f.append({6: v+(I & 3).bit_count(), 7: min(7,v+s), 8: 2*v}[target])
    cap = tuple(f[1 << i] for i in range(4))

    @cache
    def rank(k):
        return min(f[I] + sum(k[i] for i in range(4) if not I & (1 << i))
                   for I in range(16))

    # Integer flag counts on the Newton grid: at most 28 elements. Any flag
    # extends to a maximal flag, which its sequence of added minimum labels
    # determines uniquely. Include bounds for both subsequent subset sums.
    assert 128**2 * 28**8 < 2**63
    stats, failures = {}, []
    for left, right in product(combinations_with_replacement(range(cap[0]+1),2),
                               combinations_with_replacement(range(cap[2]+1),2)):
        u = left + right
        r = rank(u)
        mult = (1 + (u[0]!=u[1])) * (1 + (u[2]!=u[3]))
        axes = [range(a,a+c) if a == c else (a,) for a,c in zip(u,cap)]
        sites = list(product(*axes))
        shape = tuple(map(len,axes))
        assert max(map(sum,sites)) <= 28

        @cache
        def weight(i,a,b):
            if a == b or b == 0:
                return 1
            if a < cap[i]:
                return comb(a,b)
            return np.array([comb(n[i],b) for n in sites],dtype=np.int64)

        flats = []
        for k in product(*(range(a+1) for a in u)):
            h = rank(k)
            if all(k[i] == u[i] or rank(k[:i]+(k[i]+1,)+k[i+1:]) > h
                   for i in range(4)):
                flats.append((h,k))
        flats.sort()
        assert flats[-1] == (r,u)

        # Independently use Theorem 4.9: count flags by exact interior
        # rank set, then take the Boolean Mobius transform to get flag h.
        flags = []
        for h,k in flats:
            A = np.zeros((1 << max(0,h-1),len(sites)),dtype=np.int64)
            A[0] = 1
            for (j,l),B in zip(flats,flags):
                if not 0 < j < h or any(b>a for a,b in zip(k,l)):
                    continue
                w = 1
                for i,(a,b) in enumerate(zip(k,l)):
                    w = w * weight(i,a,b)
                start = 1 << (j-1)
                A[start:2*start] += B*w
            flags.append(A)
        beta = flags[-1].copy()
        for bit in range(max(0,r-1)):
            step = 1 << bit
            B = beta.reshape(-1,2*step,len(sites))
            B[:,step:] -= B[:,:step]
        assert beta.min() >= 0
        m = max(0,(r-1)//2)
        G = np.zeros((m+1,len(sites)),dtype=np.int64)
        for S in range(1 << max(0,r-2)):
            if not (S & (S << 1)):
                G[S.bit_count()] += beta[(len(beta)-1)^S]
        G = G.astype(object)
        if u == cap:
            expected = {6:(101,3453,6691), 7:(432,33202,157842,47319),
                        8:(6150,951105,8930292,8971321)}[target]
            assert tuple(G[:,0]) == expected

        tests = {"gamma0": G[0]}
        if m:
            tests["leading"] = G[-1]
        qs = (8,) if r == 5 else (18,) if r == 6 else (18,4) if r >= 7 else ()
        for q in qs:
            value = sum(g*(-q)**i*(q-1)**(r-1-2*i) for i,g in enumerate(G))
            tests[f"q={q}"] = value if q == 4 else -value

        rec = stats.setdefault(r,{"reps":0,"ordered":0,"certified":0,
                                  "neg":0,"min_constants":{}})
        rec["reps"] += 1
        rec["ordered"] += mult
        passed = True
        for label,values in tests.items():
            C = newton(values.reshape(shape))
            neg = int(np.count_nonzero(C < 0))
            c = int(C.flat[0])
            rec["neg"] += neg
            mins = rec["min_constants"]
            mins[label] = min(c,mins.get(label,c))
            if neg or c <= 0:
                passed = False
                if len(failures) < 10:
                    failures.append((r,u,label,c,int(C.min())))
        rec["certified"] += mult*passed
        weight.cache_clear()

    print("target",target,"all capped chambers, grouped by actual rank")
    for r,rec in sorted(stats.items()):
        print(r,rec)
    print("failed coefficient certificates",failures,flush=True)

for target in (6,7,8):
    check(target)
```
