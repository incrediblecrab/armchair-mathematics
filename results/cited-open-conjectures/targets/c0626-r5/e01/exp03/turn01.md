```python
from itertools import accumulate
from math import comb

def search(q, h, anchored):
    n = 2*q
    L = 2*(h+q)-1
    B = 1 << h
    width = n*B
    allbits = (1 << width)-1
    lanes = allbits // ((1 << n)-1)
    low = [lanes*((1 << (n-u))-1) for u in range(n)]
    xlow = [sum(((1 << n)-1) << (x*n) for x in range(B) if not (x >> j & 1))
            for j in range(h)]
    def shift(R, x, u):
        R = ((R & low[u]) << u) | ((R & ~low[u]) >> (n-u))
        while x:
            step = x & -x
            M = xlow[step.bit_length()-1]
            R = ((R & M) << (step*n)) | ((R & ~M) >> (step*n))
            x -= step
        return R

    # Replacing a term by its negative only translates its subset-sum set.
    # Some orientation avoids tau iff R is not invariant under translation by tau.
    types = [(x,u) for x in range(B) for u in range(1,q,2)]
    base = ([(0,1)] + [(1 << j,1) for j in range(h)]) if anchored else []
    # For q=4 at full affine mask rank, normalize an affine basis to these
    # masks. Adding 4 times an affine mask functional to the odd weights,
    # followed by sign choices, independently normalizes its weights to 1.
    counts = [0]*(L+1)
    path = base[:]
    R = 1
    for x,u in path:
        R |= shift(R,x,u)

    def visit(R, first):
        if R == shift(R,0,q):
            return False  # every extension stays invariant
        counts[len(path)] += 1
        if len(path) == L:
            holes = R & ~shift(R,0,q)
            y = (holes & -holes).bit_length()-1
            prev = [1]
            for x,u in path:
                prev.append(prev[-1] | shift(prev[-1],x,u))
            signed = path[:]
            for i in reversed(range(L)):
                if not ((prev[i] >> y) & 1):
                    x,u = path[i]
                    signed[i] = x,(-u)%n
                    y = ((y//n)^x)*n + (y%n-u)%n
            assert y == 0
            test = 1
            for x,u in signed:
                test |= shift(test,x,u)
            assert not (test >> q & 1)
            print("FULL CORE (mask, u mod 2q):", signed, flush=True)
            return True
        for i in range(first,len(types)):
            x,u = types[i]
            path.append((x,u))
            if visit(R | shift(R,x,u), i):
                return True
            path.pop()
        return False

    found = visit(R,0)
    best = max(i for i,c in enumerate(counts) if c)
    print("q,h =",q,h,"scope =", "full affine rank" if anchored else "all",
          "full length =",L,"found =",found,"largest avoiding length =",best,
          "normalized multisets visited at that length =",counts[best],flush=True)
    return found

for q,h,anchor in [(4,h,True) for h in range(4)] + [(8,h,False) for h in range(2)]:
    if search(q,h,anchor):
        break
```
