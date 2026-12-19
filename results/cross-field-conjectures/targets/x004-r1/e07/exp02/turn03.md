```python
from itertools import permutations
from collections import Counter

def rr(R):
    used = set()
    picks = []
    for t in range(len(R[0])):
        z = next(z for z in R[t % 2] if z not in used)
        used.add(z)
        picks.append(z)
    return picks, frozenset(picks[::2])

def heights(R):
    # H(z) counts distinct items above z in at least one report.
    above = [0] * len(R[0])
    for r in R:
        mask = 0
        for z in r:
            above[z] |= mask
            mask |= 1 << z
    return tuple(s.bit_count() for s in above)

def potentials(H):
    return sum((h+1)//2 for h in H), sum(h//2 for h in H)

def invariants(R):
    P = potentials(heights(R))
    return tuple((p + sum(a>b for k,a in enumerate(r) for b in r[k+1:])) % 2
                 for p,r in zip(P,R))

# Test a possible universal obstruction to this transposition hypothesis:
# on any allocation-changing cut, only the mover's potential changes, by +/-1.
# An odd item relabeling preserves both potentials but reverses both report signs.
for m in range(2,9):
    identity = tuple(range(m))
    stats = Counter()
    for s in permutations(identity):
        R = (identity,s)
        picks,A = rr(R)
        H = heights(R)
        P = potentials(H)
        I = invariants(R)
        flip = tuple(tuple(1-z if z<2 else z for z in r) for r in R)
        assert potentials(heights(flip)) == P
        assert invariants(flip) == tuple(1-b for b in I)
        stats["roots"] += 1
        for i,r in enumerate(R):
            other = R[1-i]
            for k,(u,v) in enumerate(zip(r,r[1:])):
                changed = r[:k]+(v,u)+r[k+2:]
                Q = (R[0],changed) if i else (changed,R[1])
                newpicks,B = rr(Q)
                stats["cuts"] += 1
                if A == B:
                    continue
                stats["active"+str(i+1)] += 1
                t = next(j for j,(a,b) in enumerate(zip(picks,newpicks)) if a!=b)
                z = min((u,v), key=other.index)
                U = set(r[:k]) | set(other[:other.index(z)])
                assert set(picks[:t]) == U and t%2 == i
                HH = heights(Q)
                assert [j for j in identity if H[j]!=HH[j]] == [z]
                assert {H[z],HH[z]} == {len(U),len(U)+1}
                PP = potentials(HH)
                assert abs(PP[i]-P[i]) == 1 and PP[1-i] == P[1-i]
                assert invariants(Q) == I
    print(m, dict(stats), flush=True)
```
