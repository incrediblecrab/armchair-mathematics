```python
from math import gcd
from collections import Counter
import numpy as np

def doubling_orbits(n):
    seen, orbits = set(), []
    for i in range(n):
        if i not in seen:
            orbit, j = [], i
            while j not in seen:
                orbit.append(j)
                seen.add(j)
                j = 2*j % n
            assert j == i
            orbits.append(orbit)
    return orbits

def field(mod):
    q = 1 << (mod.bit_length()-1)
    exp, x = [], 1
    for _ in range(q-1):
        exp.append(x)
        x <<= 1
        if x & q:
            x ^= mod
    assert x == 1 and len(set(exp)) == q-1
    mul = np.zeros((q,q), dtype=np.uint8)
    inv = np.zeros(q, dtype=np.uint8)
    for i,a in enumerate(exp):
        inv[a] = exp[-i % (q-1)]
        for j,b in enumerate(exp):
            mul[a,b] = exp[(i+j) % (q-1)]
    return q, exp, mul, inv

def echelon(A, mul, inv):
    basis, rows, det = {}, [], 1
    for s, row in enumerate(A):
        v = row.copy()
        for j in range(len(v)):
            a = int(v[j])
            if not a:
                continue
            if j in basis:
                v ^= mul[a,basis[j]]
            else:
                basis[j] = mul[inv[a],v]
                rows.append(s)
                det = int(mul[det,a])
                break
    return basis, rows, det

for n,mod,cases in [
    (63,0x43,[(0x17de,(1,2,3),53),(0x1dfe,(1,2,3),57)]),
    (85,0x11d,[(0xe76,(1,2,3),61)]),
    (127,0x83,[(0x147e3,(0,1,4),61),(0x6b81d,(0,3,5),61)])]:
    q, exp, mul, inv = field(mod)
    orbits = doubling_orbits(n)
    reps = [o[0] for o in orbits if gcd(o[0],n)==1]
    for mask,pins,target in cases:
        I = sorted(i for k,o in enumerate(orbits) if mask>>k & 1 for i in o)
        cols = sorted(set(I)-set(pins))
        assert set(pins)<=set(I) and len(cols)==target
        pairs = [(i,j,(i+j)%n) for a,i in enumerate(I) for j in I[a+1:]]
        sizes = Counter(s for i,j,s in pairs)
        assert all(v%2==0 for v in sizes.values())
        pos = {i:k for k,i in enumerate(cols)}
        results = []
        for e in reps:
            z = [exp[(q-1)//n*e*i % (q-1)] for i in range(n)]
            assert len(set(z)) == n
            A = np.zeros((n,target),dtype=np.uint8)
            for i,j,s in pairs:
                w = inv[z[i]^z[j]]
                if i in pos: A[s,pos[i]] ^= w
                if j in pos: A[s,pos[j]] ^= w
            basis, rows, det = echelon(A,mul,inv)
            results.append((len(rows), e, z[1], rows, sorted(basis), det))
        r,e,g,rows,piv,det = max(results,key=lambda t:t[0])
        print(f"n={n} mask={mask:#x} pins={pins} N={len(I)} "
              f"chords/class histogram={dict(sorted(Counter(sizes.get(s,0) for s in range(n)).items()))}")
        print("  primitive exponent:rank", [(t[1],t[0]) for t in results])
        print(f"  best e={e} g={g:#x} rank={r}/{target} minor={det:#x} "
              f"rowmask={sum(1<<s for s in rows):#x} "
              f"nonpivot vertices={[cols[k] for k in range(target) if k not in piv]}",flush=True)
```
