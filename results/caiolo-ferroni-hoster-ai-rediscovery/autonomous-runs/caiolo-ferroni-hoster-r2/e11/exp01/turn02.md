```python
from itertools import product, permutations, combinations
from math import comb, prod
from fractions import Fraction
from time import monotonic
import sympy as sp

start = monotonic()
pts = range(8)
planes = frozenset(sum(1 << i for i in q) for q in combinations(pts,4)
                   if q[0]^q[1]^q[2]^q[3] == 0)
assert len(planes) == 14
aff = [tuple(t ^ (a if v&1 else 0) ^ (b if v&2 else 0) ^ (c if v&4 else 0)
             for v in pts)
       for a,b,c in permutations(range(1,8),3) if a^b != c for t in pts]
assert len(aff) == len(set(aff)) == 1344

def literal(hyps):
    grp = [p for p in aff if all(sum(1<<p[i] for i in pts if h>>i&1) in hyps
                                for h in hyps)]
    bases = [sum(1<<i for i in q) for q in combinations(pts,4)
             if sum(1<<i for i in q) not in hyps]
    sr = [max((s&b).bit_count() for b in bases) for s in range(256)]
    def rank(c):
        return 12-sum(c)+sr[sum(1<<i for i in pts if c[i])]
    states = {}
    for c in product(range(3),repeat=8):
        s = sum(1<<i for i in pts if c[i])
        if all(sr[s^(1<<i)]==sr[s] for i in pts if c[i]==1):
            states[c] = rank(c)
    orbit = {}
    reps = []
    for c in sorted(states,key=lambda c:(states[c],c)):
        if c not in orbit:
            j = len(reps)
            reps.append(c)
            for p in grp:
                v = tuple(c[i] for i in p)
                assert v in states
                orbit[v] = j
    n = len(reps)
    rk = [states[c] for c in reps]
    assert reps[0]==(2,)*8 and reps[-1]==(0,)*8
    Z = [[0]*n for _ in reps]
    for j,c in enumerate(reps):
        for v in product(*(range(k,3) for k in c)):
            i = orbit.get(v)
            if i is not None:
                Z[i][j] += prod(comb(2-k,l-k) for k,l in zip(c,v))
    # Z_ij counts lower flats of orbit i below a fixed representative j.
    # This representation preserves convolution; rank is constant on orbits.
    U = [[0]*n for _ in reps]
    H = [[1]]
    for j in range(n):
        U[j][j] = 1
        for i in range(j):
            if Z[i][j]:
                U[i][j] = -sum(U[i][k]*Z[k][j] for k in range(i,j))
        if not j:
            continue
        out = [0]*rk[j]
        for i in range(j):
            if not Z[i][j]:
                continue
            e = rk[j]-rk[i]
            K = [0]*(e+1)
            for k in range(i,j+1):
                if U[i][k] and Z[k][j]:
                    K[rk[k]-rk[i]] += (-1)**e*U[i][k]*Z[k][j]
            assert sum(K)==0
            # K=(chi^rev)^sgn. Divide by x-1, then invert the reduced
            # kernel (whose diagonal is -1) on its bottom row.
            q = 0
            for b in range(e):
                q -= K[b]
                for a,h in enumerate(H[i]):
                    out[a+b] += q*h
        H.append(out)
    g = []
    rest = H[-1][:]
    for j in range(6):
        g.append(rest[j])
        for k in range(12-2*j):
            rest[j+k] -= g[-1]*comb(11-2*j,k)
    assert not any(rest)
    actual_flats = sum(2**c.count(1) for c in states)
    return tuple(g),tuple(H[-1]),(actual_flats,n,len(grp))

cases = [literal(S) for S in (set(),{15},planes)]
g0,g1,g14 = (case[0] for case in cases)
delta = tuple(b-a for a,b in zip(g0,g1))
assert tuple(a+14*d for a,d in zip(g0,delta))==g14
print("Direct inversion, (flat count, orbit count, group order):",
      [case[2] for case in cases])
print("gamma0",g0,"delta",delta,"gamma14",g14,"H14",cases[-1][1])
x = sp.Symbol("x")
for name,coeff in [("Gamma14",g14),("H14",cases[-1][1])]:
    P=sp.Poly.from_list(list(reversed(coeff)),x,domain=sp.QQ)
    seq=P.sturm()
    def variations(where):
        vals=[q.LC()*(-1)**q.degree() if where=="-inf" else
              q.LC() if where=="+inf" else q.eval(0) for q in seq]
        signs=[sp.sign(a) for a in vals if a]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    print(name,"square-free degree",P.sqf_part().degree(),"Sturm variations",
          [variations(z) for z in ("-inf","0","+inf")])

def ev(c,t):
    if t is None:
        return (-1)**(len(c)-1)*c[-1]
    return sum(a*t**j for j,a in enumerate(c))
seps = [Fraction(0),Fraction(-5,2279),Fraction(-1,29),Fraction(-5,29),
        Fraction(-4,5),None]
for j,t in enumerate(seps):
    # Every collection has <=56/4=14 blocks, and every cardinality
    # 0,...,14 is attained by taking a subset of the affine planes.
    signed = [(-1)**j*(ev(g0,t)+k*ev(delta,t)) for k in range(15)]
    assert min(signed)>0
    print("separator",t,"exact minimizing block count",signed.index(min(signed)),
          "signed minimum / signed baseline",min(signed)/signed[0])
print("seconds",round(monotonic()-start,2))
```
