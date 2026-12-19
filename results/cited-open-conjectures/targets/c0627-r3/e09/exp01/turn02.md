```python
from collections import Counter
import numpy as np

B = (3,4,0,0,4,0,4,0,4,0,4,0,0,0,1,1)
G = range(625)
powers = (1,5,25,125)
digits = [tuple(x//p % 5 for p in powers) for x in G]
cube = [sum(p*((v>>i)&1) for i,p in enumerate(powers)) for v in range(16)]
block = [x for x,m in zip(cube,B) for _ in range(m)]
add = [[sum(p*((a+b)%5) for p,a,b in zip(powers,u,v)) for v in digits] for u in digits]
neg = [sum(p*((-a)%5) for p,a in zip(powers,u)) for u in digits]
assert len(block) == 25 and all(sum(digits[x][i] for x in block)%5 == 0 for i in range(4))

def indexed(seq):
    # Every coefficient is at most binom(36,18), safely within int64.
    D = np.zeros((21,5,5,5,5), dtype=np.int64)
    D[0,0,0,0,0] = 1
    for n,x in enumerate(seq,1):
        k = min(n,20)
        D[1:k+1] += np.roll(D[:k], digits[x][::-1], axis=(1,2,3,4))
    return D.reshape(21,625)

base = indexed(block)
print("B indexed N5,N10,N15,N20:", [int(base[j,0]) for j in (5,10,15,20)])
holes = [None] + [np.flatnonzero(base[5+j] == 0).tolist() for j in range(1,12)]
print("hole counts for j=1..11:", [len(h) for h in holes[1:]], flush=True)

# permit[j][s] lists all next sites x for which s+x misses Sigma_(5+j)(B).
permit = [None] + [[sum(1 << add[neg[s]][h] for h in holes[j]) for s in G]
                   for j in range(1,12)]
counts = Counter()
first = {}
def grow(t, sums, candidates):
    n = len(t)
    counts[n] += 1
    first.setdefault(n,t)
    if n == 11:
        return
    for j in range(n,-1,-1):
        for s in sums[j]:
            candidates &= permit[j+1][s]
            if not candidates:
                return
    while candidates:
        bit = candidates & -candidates
        x = bit.bit_length()-1
        row = add[x]
        new = [sums[0]]
        for j in range(1,n+2):
            shifted = frozenset(row[s] for s in sums[j-1])
            new.append(shifted | sums[j] if j <= n else shifted)
        # Keep x itself available: multiplicities in T are unrestricted.
        grow(t+(x,),new,candidates)
        candidates ^= bit

grow((),[frozenset((0,))],(1<<625)-1)
print("residual B: exact numbers of avoiding extension multisets at lengths 0..11:",
      [counts[n] for n in range(12)])
n = max(counts)
t = first[n]
D = indexed(block+list(t))
assert D[20,0] == 0
print("longest surviving length:", n, "example T (least-significant coordinate first):",
      [digits[x] for x in t], "indexed N20:", int(D[20,0]))
if n < 11:
    one_more = [int(D[20,0]+D[19,neg[x]]) for x in G]
    assert min(one_more) > 0
    print("for this T, exact min/max N20 after appending any one of 625 sites:",
          min(one_more), max(one_more))
else:
    print("COUNTEREXAMPLE: full multiplicities (coordinate tuple, multiplicity):",
          [(digits[x],m) for x,m in sorted(Counter(block+list(t)).items())])
```
