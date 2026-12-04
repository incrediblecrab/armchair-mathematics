```python
from itertools import combinations, permutations
from collections import Counter
from pysat.solvers import Solver

# q=4. Use the same binary calculation for the split block: the five
# second-block directions with >=2 copies form a basis B. For m=1 these
# are f1,...,f5; for m=2 they are f1,f2+f1,...,f5+f4.
# First try witnesses using only doubled directions and padding.
V = range(32)
ALL = (1 << 32) - 1
wt = int.bit_count

def images(R):
    I = [0]*32
    for b in range(1,32):
        d = b & -b
        I[b] = I[b ^ d] ^ R[d.bit_length()-1]
    return I

actions = [[1 << sum(((v >> i) & 1) << p[i] for i in range(5))
            for v in V] for p in permutations(range(5))]
seen = set()
bases = []
for R in combinations(range(1,32),5):
    key = sum(1 << v for v in R)
    if key in seen:
        continue
    I = images(R)
    if len(set(I)) != 32:
        continue
    orb = {sum(A[v] for v in R) for A in actions}
    seen.update(orb)
    H = [0]*11
    for b in V:
        for a in V:
            H[wt(a)+wt(b)] |= 1 << (a ^ I[b])
    bases.append((R,I,H,len(orb)*120))

def double_witness(H, pads):
    for L in (15,20):
        for p in pads:
            if (L-p)%2 == 0 and H[(L-p)//2] & 1:
                return (L,p)
    return None

def sat_lift(bad):
    if any(v == ALL for v in bad) or bad[0] & 1:
        return None
    var = lambda b,i: 5*(b-1)+i+1
    with Solver(name="g3") as s:
        for b in range(1,32):
            d = b & -b
            for i in range(5):
                if b != d:
                    x,y,z = var(d,i),var(b^d,i),var(b,i)
                    for c in ([-x,-y,-z],[x,y,-z],[-x,y,z],[x,-y,z]):
                        s.add_clause(c)
                elif not bad[b]:
                    s.add_clause([var(b,i),-var(b,i)])
            for v in V:
                if bad[b] >> v & 1:
                    s.add_clause([-var(b,i) if v >> i & 1 else var(b,i)
                                  for i in range(5)])
        if not s.solve():
            return None
        pos = set(s.get_model())
        return tuple(sum((var(1<<j,i) in pos) << i for i in range(5))
                     for j in range(5))

def unsplit(R,I,H,pads):
    w = double_witness(H,pads)
    if w is not None:
        return "double "+str(w), None
    bad = [0]*32
    for ce in (0,1):
        for cf in (0,1):
            for b in V:
                s = b ^ (31 if cf else 0)
                a = I[s] ^ (31 if ce else 0)
                lowlen = wt(a)+wt(b)+ce+cf
                reachable = 0
                for p in pads:
                    # Testing 15 alone suffices by complementation.
                    h = 15-lowlen-p
                    if 0 <= h <= 20 and h%2 == 0:
                        reachable |= H[h//2]
                if not reachable:
                    continue
                carry = 0
                for i in range(5):
                    n = ce + ((a>>i)&1) + sum(
                        (((b>>j)&1)+cf)*((R[j]>>i)&1) for j in range(5))
                    assert n%2 == 0
                    carry |= ((n//2)&1)<<i
                for v in V:
                    if reachable >> (v ^ carry) & 1:
                        bad[s] |= 1<<v
                if bad[s] == ALL or bad[0]&1:
                    return "one forced lift syndrome", None
    Z = sat_lift(bad)
    if Z is None:
        return "incompatible lift syndromes", None
    M = tuple(tuple(((R[j]>>i)&1)+2*((Z[j]>>i)&1) for i in range(5))
              for j in range(5))
    return "survives", M

assert sum(B[3] for B in bases) == 31*30*28*24*16
for name,pads in (("three zeros",range(4)),("arbitrary triangle, using none or all",(0,3))):
    rep,ordr = Counter(),Counter()
    examples = []
    unresolved_split = []
    for R,I,H,mult in bases:
        outcome,M = unsplit(R,I,H,pads)
        rep[outcome] += 1
        ordr[outcome] += mult
        if M is not None and len(examples)<3:
            examples.append(M)
        if double_witness(H,pads) is None:
            unresolved_split.append((R,mult))
    print(name, "unsplit orbits",dict(rep),"ordered reductions",dict(ordr))
    print("surviving unsplit examples",examples)
    print("using only doubled directions in either split: unresolved high-basis",
          "orbits",len(unresolved_split),"ordered reductions",sum(n for _,n in unresolved_split),
          "first five",unresolved_split[:5])
```
