```python
from itertools import product, permutations, combinations, islice
from collections import Counter
import numpy as np

# At length 2kq-2 with D=kq-1, once a q-zero is known, Lemma 2.1
# forces a kq-zero for k=3,4. Verify the small disjoint-length argument.
def forced(k, packets):
    sums = {0}
    for t in packets:
        sums |= {s+t for s in sums}
    if k in sums:
        return True
    if sum(packets) > k-1:
        return False
    # At least (k+1)q-2 = D+q-1 unused terms; take exactly that many.
    return all(forced(k, packets+(j,)) for j in range(1, k+1))

for k in (3, 4):
    assert forced(k, (1,))

# Long basis counts only, ignoring both singletons and both short blocks.
# Any b-zero or kb-zero downstairs scales to a q-zero or kq-zero
# universally upstairs provided p | q/b, which kills the short output.
def classify(b, k, p):
    V = np.array(list(product(range(b), repeat=k)), dtype=np.int16)
    s = V.sum(1, dtype=np.int16)
    R = (-V @ V.T) % b
    lowV = V[np.all(V < p, axis=1)][1:]
    modp = (V @ lowV.T) % p
    powers = b**np.arange(k-1, -1, -1, dtype=np.int64)
    perms = list(permutations(range(k)))
    tabs = [V[:, perm] @ powers for perm in perms[1:]]
    radix = len(V)**np.arange(k-1, -1, -1, dtype=np.int64)
    it = combinations(range(1, len(V)), k)
    fact = len(perms)
    hist = Counter()
    reps = []
    while batch := list(islice(it, 4096)):
        I = np.array(batch, dtype=np.int16)
        vals = [modp[I[:, j]] for j in range(k)]
        valid = ~np.any(np.bitwise_or.reduce(vals) == 0, axis=1)
        I = I[valid]
        length = s + sum(R[I[:, j]] for j in range(k))
        big = np.any(length == k*b, axis=1)
        small = np.any(length == b, axis=1)
        flags = small.astype(int)+2*big
        for flag, n in zip(*np.unique(flags, return_counts=True)):
            hist[int(flag)] += fact*int(n)
        I = I[flags == 0]
        keys = I @ radix
        for tab in tabs:
            if not len(I):
                break
            keep = (np.sort(tab[I], axis=1) @ radix) >= keys
            I, keys = I[keep], keys[keep]
        for rows in I:
            orb = {tuple(sorted((V[rows][:, perm] @ powers).tolist())) for perm in perms}
            reps.append((V[rows], len(orb)*fact))
    assert sum(m for _,m in reps) == hist[0]
    return hist, reps

for b, k, p in ((4,3,2), (3,4,3)):
    hist, reps = classify(b,k,p)
    print("base,rank,p", (b,k,p), "neither / small only / target only / both",
          [hist[i] for i in range(4)], "remaining orbits", len(reps),
          "first residual", reps[0][0].tolist() if reps else None, flush=True)
    if k == 3:
        # Lift remaining binary blocks to 8. Test the actual short rows
        # at q=8 and the short-independent projection certificates for q>=16.
        Y = np.array(list(product(range(8), repeat=3)), dtype=np.int16)
        sy = Y.sum(1, dtype=np.int16)
        T = np.array(list(product(range(2), repeat=3)), dtype=np.int16)
        residual_actual = residual_larger = 0
        for A, mult in reps:
            R = [r + 4*T for r in A]
            a, b1, c = [(-r @ Y.T) % 8 for r in R]
            L = sy+a[:,None,None,:]+b1[None,:,None,:]+c[None,None,:,:]
            residual_larger += mult*int((~np.any((L==8)|(L==24), axis=-1)).sum())
            for row in T:
                length = L + ((-Y @ row) % 2)
                residual_actual += mult*int((~np.any((length==8)|(length==24), axis=-1)).sum())
        print("binary q=8 uncovered (long block,short row) pairs", residual_actual,
              "of", 44040192*8, "q>=16 uncovered long blocks mod 8", residual_larger,
              "of", 44040192, flush=True)
```


