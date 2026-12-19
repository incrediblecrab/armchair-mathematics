```python
from fractions import Fraction
from math import comb, factorial, gcd, prod
import sympy as s

# Let the width grow: J_R={2,...,R}. Compute the exact maximum and its
# Chebotarev density even when different ranks' permutation parities are linked.
x = s.symbols("x")
last = 16
ranks = range(2, last+1)
d, Q, D, N, bad = {}, {}, {}, {}, {}
def sc(a):
    assert a > 0
    return prod(int(l) for l,e in s.factorint(a).items() if e % 2)

for r in ranks:
    d[r] = r//2
    f = s.Poly.from_list([(-1)**k*comb(r,k)*comb(2*r-2*k,r)
                          for k in range(d[r]+1)], x).primitive()[1]
    Q[r] = f
    D[r] = sc(f.discriminant())
    N[r] = sc((-1)**d[r]*f.TC()*f.LC())
    bad[r] = abs(bad.get(r-1,2)*int(f.LC()*f.TC()*f.discriminant())
                 *prod(int(f.resultant(Q[t])) for t in range(2,r)))
    assert bad[r]  # The nonzero-root product over Q is squarefree.

# Projection to each rank is S_d: a d-cycle, a (d-1)-cycle for d>=3,
# and a power of a permutation which is a transposition.
# In the joint base action, a pure 3-cycle and conjugation by S_d
# generate that rank's entire pure alternating group.
local, pure3, mixed = set(), {}, {}
def missing(R):
    return [(r, kind) for r in range(2,R+1) if d[r]>=2
            for kind,ok in (("transitive",(r,"full") in local),
                            ("2-transitive",d[r]==2 or (r,"almost") in local),
                            ("swap",(r,"swap") in local),
                            ("pure3",d[r]==2 or (R,r) in pure3),
                            ("mixed",(R,r) in mixed)) if not ok]

for pp in s.primerange(37, 16000):
    p = int(pp)
    todo = [R for R in range(4,last+1) if missing(R) and bad[R] % p]
    if not todo:
        if not missing(last) and all(not missing(R) for R in range(4,last)):
            break
        continue
    cycles = {}
    for r in range(2,max(todo)+1):
        fs = Q[r].set_modulus(p).factor_list()[1]
        assert all(e==1 for g,e in fs)
        cycles[r] = []
        for g,_ in fs:
            k = g.degree()
            u = (-1)**k*int(g.TC())*pow(int(g.LC()),-1,p) % p
            cycles[r].append((k,int(pow(u,(p-1)//2,p)==p-1)))
        ks = [k for k,b in cycles[r]]
        if ks == [d[r]]:
            local.add((r,"full"))
        if d[r]-1 in ks:
            local.add((r,"almost"))
        if [k for k in ks if k%2==0] == [2]:
            local.add((r,"swap"))
    for R in todo:
        threes = [(r,k) for r in range(2,R+1) for k,b in cycles[r] if k%3==0]
        if len(threes)==1 and threes[0][1]==3:
            pure3.setdefault((R,threes[0][0]),p)
        # Raise Frob to the lcm of cycle lengths. Its flips on a k-cycle
        # are nonzero iff the signed cycle is negative and lcm/k is odd.
        v2 = max((k & -k) for r in range(2,R+1) for k,b in cycles[r])
        for r in range(4,R+1):
            if len({int(b and (k & -k)==v2) for k,b in cycles[r]})==2:
                mixed.setdefault((R,r),p)

# Commuting a mixed sign vector with a pure base 3-cycle with unequal
# bits gives a pure two-bit vector, hence all even sign vectors for d>=3.
# For d=2, D4 and D5 are independent, so choose a base swap at the desired
# quadratic and identity at the other. The commutator's contributions
# in higher degrees are even and can be removed using the previous step.
assert gcd(D[4],D[5]) not in (D[4],D[5]) and D[4]!=D[5]
# The commutator group projects onto all pure alternating groups:
# commute a pure 3-cycle with an element swapping two of its three letters
# in that block. Thus any allowed joint signature permits all permutations
# and sign vectors of its specified blockwise parities.
for R in range(4,last+1):
    J = list(range(2,R+1))
    signature_classes = [a for r in J for a in (D[r],N[r])]
    V = {0}
    for l in set().union(*(set(s.factorint(a)) for a in signature_classes)):
        col = sum(1<<i for i,a in enumerate(signature_classes) if a%l==0)
        V |= {z^col for z in V}
    order = len(V)*prod(2**(d[r]-1)*factorial(d[r])//(2 if d[r]>=2 else 1)
                        for r in J)
    cap = sum(d[r] for r in J)
    best = -1
    ways = 0
    loss_patterns = set()
    for z in V:
        losses = []
        count = 1
        for i,r in enumerate(J):
            disc, norm = (z>>(2*i))&1, (z>>(2*i+1))&1
            if disc:
                losses.append((r,2))
                count *= d[r]*(d[r]-1)
            elif norm != d[r]%2:
                losses.append((r,1))
                count *= d[r]
        t = cap-sum(n for r,n in losses)
        if t>best:
            best, ways, loss_patterns = t,0,set()
        if t==best:
            ways += count
            loss_patterns.add(tuple(losses))
    # Directly score every prime where the prefix can possibly suffice,
    # including primes dividing a resultant. Count union, not incidences.
    peak = None
    best_fraction = None
    for pp in s.primerange(2*R+1, 2*cap+2):
        p = int(pp)
        m = (p-1)//2
        ns = set(range(1,p))-{a*a%p for a in range(1,m+1)}
        first = {}
        for c in ns:
            a = b = 1
            for r in J:
                a,b = b, ((2*r-1)*(c if r%2==0 else 1)*b-(r-1)**2*a)%p
                if b==0:
                    first[c]=r
                    break
        t = len(first)
        if t==m:
            print("COUNTEREXAMPLE:",p,R,sorted(first.items()),flush=True)
            raise SystemExit
        peak = t if peak is None else max(t,peak)
        candidate = (Fraction(t,m),-p,t,m)
        best_fraction = candidate if best_fraction is None else max(candidate,best_fraction)
    print("R, capacity, T bound, certified exact density (or missing checks),",
          "max T in size range, best fraction there (ratio,-p,T,m):",
          R,cap,best,Fraction(ways,order) if not missing(R) else missing(R),
          peak,best_fraction,flush=True)
    if R in (6,8,12,16):
        print("optimal rank-loss patterns:",sorted(loss_patterns)[:10],
              "total:",len(loss_patterns),flush=True)
```
