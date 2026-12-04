```python
from itertools import combinations, permutations
from collections import Counter
from pysat.solvers import Solver

# Write q=4d. The top two digits of every standard-direction cap q-1
# supply d and 2d copies. In the split block they supply d copies per
# direction of a low basis C and 2d per direction of a high basis B.
# Equal top digits use the same basis; unequal digits use the two
# different bases. A 20-term core witness modulo 4 in these bundles,
# replicated d times, is an actual 5q-term witness without any padding.
V = range(32)
ALL = (1 << 32)-1
wt = int.bit_count

def images(R):
    I = [0]*32
    for b in range(1,32):
        bit = b & -b
        I[b] = I[b^bit] ^ R[bit.bit_length()-1]
    return I

def layers(I):
    H = [0]*11
    for b in V:
        for a in V:
            H[wt(a)+wt(b)] |= 1 << (a^I[b])
    return H

acts = [[1 << sum(((v>>i)&1)<<p[i] for i in range(5)) for v in V]
        for p in permutations(range(5))]
seen, bad_high = set(), []
for R in combinations(range(1,32),5):
    key = sum(1<<v for v in R)
    if key in seen:
        continue
    I = images(R)
    if len(set(I)) != 32:
        continue
    orb = {sum(A[v] for v in R) for A in acts}
    seen.update(orb)
    H = layers(I)
    if H[5] != ALL:
        bad_high.append((R,H,len(orb)))

def lift_exception(C,H):
    if H[10] & 1:
        return "all doubled", None
    I = images(C)
    relevant = [(b,I[b],H[10-(wt(b)+wt(I[b]))//2]) for b in range(1,32)
                if (wt(b)+wt(I[b]))%2 == 0]
    if any(reachable == ALL for b,a,reachable in relevant):
        return "full layer", None
    # The low basis modulo 4 is C+2Z. Once b selects its low terms, a
    # is forced by parity. The higher bundles can supply exactly the
    # syndromes in 'reachable'. Forbid every Z*b yielding a witness.
    var = lambda b,i: 5*(b-1)+i+1
    with Solver(name='g3') as s:
        for b in range(1,32):
            d = b & -b
            for i in range(5):
                x = var(b,i)
                if b == d:
                    s.add_clause([x,-x])
                else:
                    y,z = var(b^d,i),var(d,i)
                    for cl in ([-x,-y,-z],[x,y,-z],[-x,y,z],[x,-y,z]):
                        s.add_clause(cl)
        for b,a,reachable in relevant:
            carry = 0
            for i in range(5):
                n = ((a>>i)&1)+sum((C[j]>>i)&1 for j in range(5) if b>>j&1)
                assert n%2 == 0
                carry |= ((n//2)&1)<<i
            for v in V:
                if reachable>>(v^carry)&1:
                    s.add_clause([-var(b,i) if v>>i&1 else var(b,i) for i in range(5)])
        if not s.solve():
            return "incompatible lift syndromes", None
        pos = set(s.get_model())
        Z = tuple(sum((var(1<<j,i) in pos)<<i for i in range(5)) for j in range(5))
        return "unresolved", Z

# If H_B[5] is full, the previous turn's one-digit induction applies:
# a witness modulo q/2 lifts by adding exactly five q/2-sized bundles.
# For bad B and equal top digits, the previous turn settled all lifts.
# Test the remaining two ordered transitions, for every bad B.
stats, unresolved, patterns = {}, {}, {}
for label in ("B=F,C=adjacent", "B=adjacent,C=F"):
    stat, hard, patt, cache = Counter(), [], Counter(), {}
    for R,H,norb in bad_high:
        for B in permutations(R):
            if label == "B=F,C=adjacent":
                C = (B[0],) + tuple(B[i-1]^B[i] for i in range(1,5))
            else:
                x = 0
                C = tuple((x:=x^v) for v in B)
            # Core existence ignores the ordering of C's low bundles.
            ck = (R,tuple(sorted(C)))
            if ck not in cache:
                cache[ck] = lift_exception(ck[1],H)
            verdict,Z = cache[ck]
            stat[verdict] += norb
            if Z is not None:
                patt[R] += norb
                if len(hard) < 6:
                    hard.append((B,ck[1],Z))
    stats[label],unresolved[label],patterns[label] = dict(stat),hard,dict(patt)
    assert sum(stat.values()) == 365760
for label in stats:
    print(label, "ordered high bases by certificate:", stats[label])
    print("unresolved by high-basis orbit:",patterns[label])
    print("examples (ordered B, sorted C, upper bits of corresponding C lift):",
          unresolved[label])
print("If both unresolved counts vanish, q=4 base + one-digit induction or",
      "a top-two-digit scalable witness exhausts all split m at every q>=4.")
```
