```python
from itertools import combinations
from fractions import Fraction
from time import monotonic
import numpy as np

start = monotonic()
deadline = start + 265

def fano_systems():
    # A Steiner triple system on seven labels is a relabeling of the Fano plane.
    triples = [sum(1 << i for i in t) for t in combinations(range(7), 3)]
    def extend(chosen, left, used):
        if len(chosen) == 7:
            yield chosen
            return
        for k in range(left, len(triples)):
            t = triples[k]
            ij = frozenset(combinations((j for j in range(7) if t >> j & 1), 2))
            if not used & ij:
                yield from extend(chosen + [t], k + 1, used | ij)
    return list(extend([], 0, frozenset()))

systems = fano_systems()
assert len(systems) == 30
five = [m for m in range(128) if m.bit_count() == 5]
six = [m for m in range(128) if m.bit_count() == 6]
for L in systems:
    unions = [0]
    for l in L:
        unions += [u | l for u in unions]
    coeff = [0]*128
    for i in range(1,128):
        coeff[unions[i]] += 1 if i.bit_count() % 2 else -1
    assert coeff == [(m in L) - (m in five) + 3*(m in six) - 6*(m == 127)
                     for m in range(128)]

def shapes(n):
    # Positive alternating run and gap lengths; quotient rotation but not reflection.
    for r in (1,2,3):
        for ends in combinations(range(1,n), 2*r-1):
            e = (0,) + ends + (n,)
            sizes = tuple(e[i+1]-e[i] for i in range(2*r))
            if not 3 <= sum(sizes[::2]) <= n-4:
                continue
            if any(sizes[2*i:]+sizes[:2*i] <= sizes for i in range(1,r)):
                continue  # also excludes periodic D
            yield sum(((1 << sizes[2*i])-1) << e[2*i] for i in range(r))

def shiftsets(n):
    def canonical(T):
        if len(set(T)) != 7:
            return None
        return min(tuple(sorted((u-t) % n for u in T)) for t in T)
    tests = set()
    for s in range(1,n):
        tests.add(canonical([(s*i)%n for i in range(7)]))
    # Move one or two selected shifts independently off the equally spaced grid.
    base = [(n*i)//7 for i in range(7)]
    for i in range(7):
        for u in (-1,1):
            T = base.copy()
            T[i] = (T[i]+u)%n
            tests.add(canonical(T))
    for j in (1,2,3):
        for u in (-1,1):
            for v in (-1,1):
                T = base.copy()
                T[0],T[j] = u % n,(T[j]+v) % n
                tests.add(canonical(T))
    return sorted(t for t in tests if t is not None)

if hasattr(np, "bitwise_count"):
    def pc(x):
        return np.bitwise_count(x).astype(np.int64)
else:
    lut = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
    def pc(x):
        return lut[x.view(np.uint8).reshape(x.shape+(8,))].sum(axis=-1,dtype=np.int64)

def search(n):
    Ds = np.array(list(shapes(n)),dtype=np.uint64)
    Ts = shiftsets(n)
    full = (1 << n)-1
    d = pc(Ds)
    # Compare ratios exactly on the common denominator 2^n.
    best = below = ties = progress = 0
    best_case = below_case = None
    for lo in range(0,len(Ds),768):
        x = Ds[lo:lo+768]
        scale = np.left_shift(1,n-d[lo:lo+len(x)])
        R = [((x << j) | (x >> (n-j))) & full for j in range(n)]
        A = np.empty((128,len(x)),dtype=np.uint64)
        A[0] = full
        for T in Ts:
            if monotonic() > deadline:
                print("partial", n, "D,T pairs", progress, "ties",ties,
                      "best",Fraction(best,1<<n),best_case,flush=True)
                return False
            for j,t in enumerate(T):
                b = 1 << j
                np.bitwise_and(A[:b],R[t],out=A[b:2*b])
            M = np.left_shift(1,pc(A))
            correction = 3*M[six].sum(axis=0)-M[five].sum(axis=0)-6*M[-1]
            progress += len(x)
            for L in systems:
                C = correction + M[L].sum(axis=0)
                V = C*scale
                i = int(V.argmax())
                v = int(V[i])
                def record(i):
                    D = int(x[i])
                    return (D,T,tuple(L),int(C[i]),1 << D.bit_count())
                if v > best:
                    best, best_case = v, record(i)
                if v > (1<<n):
                    D = int(x[i])
                    BW = [full ^ (((D << t) | (D >> (n-t))) & full) for t in T]
                    generators = [int(np.bitwise_or.reduce([BW[j] for j in range(7)
                                                           if l >> j & 1])) for l in L]
                    assert all(any(a & b & q == q for q in BW)
                               for a in generators for b in generators)
                    U = [0]
                    for a in generators:
                        U += [b|a for b in U]
                    check = sum((1 if I.bit_count()%2 else -1) << (n-U[I].bit_count())
                                for I in range(1,128))
                    assert check == int(C[i])
                    print("WIN n,D,T,lines,size,target",n,record(i),
                          "generators",generators,flush=True)
                    return False
                if v == 1<<n:
                    ties += int((V == v).sum())
                    V = np.where(V < v,V,0)
                    i = int(V.argmax())
                    v = int(V[i])
                if v > below:
                    below, below_case = v, record(i)
    print("complete",n,"primitive Ds",len(Ds),"shift sets",len(Ts),
          "Fano systems tested",30*progress,"ties",ties,
          "best",Fraction(best,1<<n),best_case,"best strict",Fraction(below,1<<n),
          below_case,"seconds",round(monotonic()-start,1),flush=True)
    return True

for n in (14,15,16,20,21,22,27,28,29,17,18,19,23,24,25,26,34,35,36):
    if not search(n):
        break
```
