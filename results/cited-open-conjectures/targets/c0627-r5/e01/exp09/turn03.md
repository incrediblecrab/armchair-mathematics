```python
from itertools import combinations, permutations
from collections import Counter
from pysat.solvers import Solver

V = range(32)
ALL = (1 << 32) - 1
wt = int.bit_count

def images(R):
    I = [0]*32
    for b in range(1,32):
        d = b & -b
        I[b] = I[b^d] ^ R[d.bit_length()-1]
    return I

def layers(R,I):
    H = [0]*11
    for b in V:
        for a in V:
            H[wt(a)+wt(b)] |= 1 << (a ^ I[b])
    return H

actions = [[1 << sum(((v>>i)&1)<<p[i] for i in range(5)) for v in V]
           for p in permutations(range(5))]
seen, bases = set(), []
for R in combinations(range(1,32),5):
    key = sum(1<<v for v in R)
    if key in seen:
        continue
    I = images(R)
    if len(set(I)) != 32:
        continue
    orb = {sum(A[v] for v in R) for A in actions}
    seen.update(orb)
    bases.append((R,I,layers(R,I),len(orb)*120))

# At q=4 every split has a full doubled second basis B, regardless of
# m. Try only its doubled terms, doubled standard terms, and optionally
# all five low standard terms plus their closer (length 6, sum 2*ones).
# This test does not need the single terms from the second block at all.
def base4(H,pads):
    for first in (0,1):
        for L in (15,20):
            for p in pads:
                h = L-6*first-p
                if 0 <= h <= 20 and h%2 == 0 and H[h//2] >> (31*first) & 1:
                    return (L,p,first,h//2)
    return None

for name,pads in (("zero",range(4)),("triangle",(0,3))):
    stat = Counter()
    missing = []
    for R,I,H,mult in bases:
        w = base4(H,pads)
        stat[w] += mult
        if w is None:
            missing.append(R)
    print("q=4",name,"(length,pad,all five first singles+closer,#doubles):",dict(stat))
    print("missed high-basis orbits:",missing[:12],"number:",len(missing))

# From d to 2d an unsplit construction acquires d copies of each
# nonclosing direction. A length-5d zero sum at d leaves an arbitrary
# binary carry modulo 2d. H[5]==ALL allows it to be canceled while
# adding exactly 5d terms. The closers and zero-sum triangle reduce
# compatibly at every level. Thus q=4 suffices on these entire towers.
# For the other towers try the scalable q=4 *core* test: a core witness
# of length 20 scales to length 5q by multiplying its counts by q/4.
def possible_core_exception(R,I,H):
    if I[31] == 31:
        return None
    bad = [0]*32
    for b in range(1,32):
        a = I[b]
        w = wt(a)+wt(b)
        if w%2:
            continue
        reachable = H[10-w//2]
        if reachable == ALL:
            return None
        carry = sum(((((a>>i)&1)+sum((R[j]>>i)&1 for j in range(5)
                                       if (b>>j)&1))//2%2)<<i for i in range(5))
        bad[b] = sum(1<<v for v in V if reachable >> (carry^v) & 1)
    var = lambda b,i: 5*(b-1)+i+1
    with Solver(name="g3") as s:
        for b in range(1,32):
            d = b & -b
            for i in range(5):
                x = var(b,i)
                if d == b:
                    s.add_clause([x,-x])
                else:
                    y,z = var(d,i),var(b^d,i)
                    for c in ([-x,-y,-z],[x,y,-z],[-x,y,z],[x,-y,z]):
                        s.add_clause(c)
            for v in V:
                if bad[b] >> v & 1:
                    s.add_clause([-var(b,i) if v>>i&1 else var(b,i) for i in range(5)])
        if not s.solve():
            return None
        pos = set(s.get_model())
        return tuple(sum((var(1<<j,i) in pos)<<i for i in range(5)) for j in range(5))

stat, hard = Counter(), []
for R,I,H,mult in bases:
    if H[5] == ALL:
        stat["induction (q=4 unsplit established on turn 2)"] += mult
    else:
        Z = possible_core_exception(R,I,H)
        if Z is None:
            stat["scalable core for every lift"] += mult
        else:
            stat["unresolved by these two tests"] += mult
            hard.append((R,32-wt(H[5]),Z))
print("all dyadic q>=4, unsplit, either padding:",dict(stat))
print("unresolved orbits (R, number of missing weight-5 syndromes, sample Z):",hard)

# For the split induction, write the larger parameter as m=m0+b*d,
# 0<=m0<d. Reducing the copy caps modulo d leaves exactly the split at
# m0, with d extra copies in each direction of one binary basis:
# B0=F or B1=(f1,f2+f1,...,f5+f4). Include m0=0,d-1 at the base.
# Ranking each binary basis by a bit-set key avoids scanning its lifts.
good, other = set(), set()
for R,I,H,_ in bases:
    dst = good if H[5]==ALL else other
    dst.update(sum(A[v] for v in R) for A in actions)
split_stat = Counter()
for R,I,H,mult in bases:
    for F in permutations(R):
        B = (F[0],) + tuple(F[i-1]^F[i] for i in range(1,5))
        k = sum(1<<v for v in B)
        assert k in good or k in other
        split_stat[(H[5]==ALL,k in good)] += mult//120
assert sum(split_stat.values()) == 31*30*28*24*16
print("ordered F by full weight-5 layer for (B0,B1):",dict(split_stat))
```
