```python
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

def C(k):
    return comb(2*k, k)//(k+1)

def experiment(n):
    full = (1 << n) - 1
    lengths = list(range(3, n//2 + 1))
    chords = [(a,b) for a,b in combinations(range(n),2)
              if min(b-a,n-b+a) in lengths]
    length = np.array([min(b-a,n-b+a) for a,b in chords])
    arc = [((1 << b) - (1 << (a+1))) for a,b in chords]
    def rotate(m,s):
        return ((m << s) | (m >> (n-s))) & full
    def reflect(m):
        return sum(((m >> t) & 1) << (-t % n) for t in range(n))

    # Column 0 counts all fillings; the other columns require one chord.
    # First count containment of the prescribed ears, then invert to exact ears.
    H = np.zeros((full+1, 1+len(chords)), dtype=np.int64)
    for m in range(full+1):
        if m & rotate(m,1):
            continue
        r = m.bit_count()
        H[m,0] = C(n-2-r)
        for t,(a,b) in enumerate(chords):
            if m & ((1 << a) | (1 << b)):
                continue
            u = (m & arc[t]).bit_count()
            H[m,t+1] = C(b-a-1-u) * C(n-(b-a)-1-(r-u))
    for t in range(n):
        step = 1 << t
        v = H.reshape(-1,2*step,H.shape[1])
        v[:,:step] -= v[:,step:]
    assert (H >= 0).all() and int(H[:,0].sum()) == C(n-2)
    masks = list(map(int,np.flatnonzero(H[:,0])))
    assert all(int(H[[m for m in masks if m >> t & 1],0].sum()) == C(n-3)
               for t in range(n))
    for j in lengths:
        a,b = (H[:,chords.index(c)+1] for c in [(0,j),(1,j+1)])
        z = H[:,0]-a-b
        assert min(z) >= 0 and a.sum() == b.sum() == C(j-1)*C(n-j-1)
        print(n,j,"(neither,h,k)",tuple(map(int,(z.sum(),a.sum(),b.sum()))),
              "class counts",tuple(int((v>0).sum()) for v in (z,a,b)),flush=True)

    def orbit(m):
        return tuple(sorted({rotate(v,s) for v in (m,reflect(m)) for s in range(n)}))
    orbs = sorted({orbit(m) for m in masks},key=lambda o:(o[0].bit_count(),o[0]))
    oi = {m:i for i,o in enumerate(orbs) for m in o}
    target = [sum(int(H[m,0]) for m in o) for o in orbs]
    print(n,"masks/orbits",len(masks),len(orbs),flush=True)
    Q = np.zeros_like(H[:,1:], dtype=float)
    Q[masks] = H[masks,1:]/H[masks,0,None]

    # Pack columns for all lengths jointly, and for each requested single length.
    singles = lengths if n == 13 else [n//2]
    cols = {key:{} for key in [0,*singles]}
    @cache
    def choices(r):
        first = r & -r
        return [m for m in masks if m & first and (m & r) == m]
    def visit(r,lo,pack,qsum):
        if not r:
            typ = tuple(sorted(oi[m] for m in pack))
            bad = set(length[qsum > 1+1e-10])
            if not bad:
                cols[0].setdefault(typ,pack)
            for j in singles:
                if j not in bad:
                    cols[j].setdefault(typ,pack)
            return
        for m in choices(r):
            if oi[m] >= lo:
                visit(r^m,lo,pack+(m,),qsum+Q[m])
    for i,o in enumerate(orbs):
        m = o[0]
        visit(full^m,i,(m,),Q[m])
    print(n,"pack orbit-count columns", {k:len(v) for k,v in cols.items()},flush=True)

    def certify(key):
        types = sorted(cols[key])
        if not types:
            return False
        A = np.zeros((len(orbs),len(types)),dtype=int)
        for t,typ in enumerate(types):
            for i in typ:
                A[i,t] += 1
        res = linprog(np.zeros(len(types)),A_eq=A,b_eq=target,
                      bounds=(0,None),method="highs-ds")
        if not res.success:
            print(n,key,"no certificate in these columns:",res.message,flush=True)
            return False
        supp = np.flatnonzero(res.x > 1e-8)
        B = Matrix(A[:,supp])
        x, free = B.gauss_jordan_solve(Matrix(target))
        assert not len(free) and B*x == Matrix(target) and all(z > 0 for z in x)
        # Verify the actual averaged inequalities, not just the LP matrix.
        coverage = dict.fromkeys(masks,Fraction(0))
        words = []
        for t,z in zip(supp,x):
            p = sorted(cols[key][types[t]],key=lambda m:m & -m)
            assert all(not a&b for a,b in combinations(p,2)) and sum(p)==full
            for c in range(len(chords)):
                if key == 0 or length[c] == key:
                    assert sum(Fraction(int(H[m,c+1]),int(H[m,0])) for m in p) <= 1
            delta = Fraction(int(z.p),int(z.q)*2*n)
            for m in p:
                for v in (m,reflect(m)):
                    for s in range(n):
                        coverage[rotate(v,s)] += delta
            words.append(''.join(str(next(i for i,m in enumerate(p) if m>>v&1))
                                 for v in range(n)))
        assert all(coverage[m] == int(H[m,0]) for m in masks)
        assert sum(x) == C(n-3)
        print("EXACT",n,"length",key or "all","optimum",sum(x),"basis",len(x),
              "max denominator",max(z.q for z in x),flush=True)
        # Each word partitions vertices by equal digits. Coefficients are the
        # unique solution of B*x=target and need not be transmitted separately.
        print("PACKS",n,key," ".join(words),flush=True)
        return True
    if not certify(0):
        for j in singles:
            assert certify(j)

for n in (13,14):
    experiment(n)
```
