```python
from itertools import combinations, permutations
from time import monotonic
import numpy as np

def run():
    start = monotonic()
    E = (1, 4, 16)
    V = range(64)
    xyz = [(v & 3, (v >> 2) & 3, v >> 4) for v in V]
    def pack(a):
        return a[0] + 4*a[1] + 16*a[2]
    add = [[pack(tuple((a+b) % 4 for a,b in zip(xyz[u], xyz[v])))
            for v in V] for u in V]
    neg = [pack(tuple(-a % 4 for a in xyz[v])) for v in V]
    mul = [[pack(tuple(k*a % 4 for a in xyz[v])) for v in V] for k in range(4)]
    par = [sum((a & 1) << i for i,a in enumerate(xyz[v])) for v in V]
    w = np.array([sum(a) for a in xyz], dtype=np.int16)
    orbit_maps = [[pack(tuple(a[i] for i in p)) for a in xyz]
                  for p in permutations(range(3))]
    reps = {}
    for F in combinations(V, 3):
        a,b,c = (par[v] for v in F)
        if a == 0 or b in (0,a) or c in (0,a,b,a^b):
            continue
        canon = min(tuple(sorted(p[v] for v in F)) for p in orbit_maps)
        reps[canon] = reps.get(canon, 0) + 1
    assert sum(reps.values()) * 6 == 168 * 512
    print("basis orbits, unordered bases:", len(reps), sum(reps.values()), flush=True)

    # A cyclic permutation of a tripled site preserves the equation system.
    # XORing a solution with its two rotations makes this triple constant,
    # leaves all other labels unchanged, and preserves every RHS (=1).
    # Then subtract the homomorphism Q -> F2 specified by the three E labels.
    # Thus z needs just 7 bits: three F labels followed by four extra labels.
    ALL = (1 << 128) - 1
    allow = []
    for J in range(16):
        single = [sum(1 << z for z in range(128)
                      if ((r | (J << 3)) & z).bit_count() % 2 == 1)
                  for r in range(8)]
        t = [ALL] * 256
        for R in range(1,256):
            lo = R & -R
            t[R] = t[R ^ lo] & single[lo.bit_length()-1]
        allow.append(t)

    # Row x, column b: E counts a are uniquely -x-Fb (residues 0..3).
    negadd = np.array([[add[neg[x]][neg[y]] for y in V] for x in V])
    rbit = np.array([1 << r for r in par], dtype=np.uint8)
    counts = [0]*5
    weighted = [0]*5

    def indexed_dp(terms):
        dp = [[0]*128 for _ in range(13)]
        dp[0][0] = 1
        for i,(h,q) in enumerate(terms):
            for k in range(min(12,i+1), 0, -1):
                for g,n in enumerate(dp[k-1]):
                    if n:
                        dp[k][(((g >> 6)^h) << 6) | add[g & 63][q]] += n
        return dp[12][0]

    for index,(F,orbit_size) in enumerate(sorted(reps.items())):
        fb = [add[add[mul[a][F[0]]][mul[b][F[1]]]][mul[c][F[2]]]
              for a,b,c in xyz]
        lens0 = w[negadd[0,fb]] + w
        R0 = int(np.bitwise_or.reduce(rbit, where=(lens0 == 12), initial=0))
        root = allow[0][R0]
        if root:
            counts[0] += 1
            weighted[0] += orbit_size
            lens = w[negadd[:,fb]] + w
            # R[j,x] records all parity vectors of F counts from core
            # completions of length 12-j to an extra-subset sum x.
            R = [np.bitwise_or.reduce(np.where(lens == 12-j, rbit, 0), axis=1)
                 for j in range(5)]
            assert int(R[0][0]) == R0
            tab = [[allow[J][v] for v in R[J.bit_count()].tolist()]
                   for J in range(16)]
            options = [q for q in V if root & tab[1][q]]

            def dfs(extra, sums, live):
                B = len(sums)
                d = len(extra) + 1
                for q in options:
                    if extra and q < extra[-1]:
                        continue
                    m = live
                    for J,x in enumerate(sums):
                        m &= tab[B+J][add[x][q]]
                        if not m:
                            break
                    if not m:
                        continue
                    counts[d] += 1
                    weighted[d] += orbit_size
                    nxt = extra + (q,)
                    if d == 4:
                        z = (m & -m).bit_length()-1
                        terms = ([(0,e) for e in E for _ in range(3)]
                                 + [((z >> i) & 1,f) for i,f in enumerate(F)
                                    for _ in range(3)]
                                 + [((z >> (3+i)) & 1,v) for i,v in enumerate(nxt)])
                        N = indexed_dp(terms)
                        print("F, extras, labels:", F, nxt, z)
                        print("explicit (h,q1,q2,q3):", [(h,*xyz[q]) for h,q in terms])
                        print("independent indexed N12:", N, flush=True)
                        assert N == 0
                        return True
                    if dfs(nxt, sums + [add[x][q] for x in sums], m):
                        return True
                return False
            if dfs((), [0], root):
                return
        if monotonic()-start > 260 and index+1 < len(reps):
            print("PARTIAL: completed orbits", index+1, "of", len(reps),
                  "consistent prefixes", counts, flush=True)
            return
    print("COMPLETE. Consistent prefixes at lengths 18..22:", counts)
    print("Same counts weighted by unordered-F orbit sizes:", weighted)

run()
```
