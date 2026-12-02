```python
from math import prod
from functools import cache
from sympy import ZZ
from sympy.polys.rings import ring

R, s, z, v = ring("s,z,v", ZZ)
q, L = 2+s, 1+v
Q = [q**i for i in range(8)]
Y, W = Q[7]*(1+z), Q[5]*(1+z)*v  # q^n=Y, q^w=W/L

def product(factors):
    return prod(factors, start=R.one)

den = {(i,j): product(Q[j]-Q[h] for h in range(i,j))
       for j in range(1,7) for i in range(j)}
D = den[0,6]
D2 = int(D[(0,0,0)])

@cache
def flag_num(j,l):
    if not j:
        return L**6
    full = product((Y-Q[h])*L for h in range(j))
    removed = product(W-Q[h]*L for h in range(j))
    return (full-removed)*L**(6-j)*product(Y-Q[h] for h in range(j,l))

groups = {}
stable = [S for S in range(32) if not (S & (S<<1))]
for m in range(64):
    ranks = [i+1 for i in range(6) if m & (1<<i)]
    jl = (ranks[0],ranks[-1]) if ranks else (0,0)
    scale = D.exquo(product(den[i,j] for i,j in zip([0]+ranks,ranks)))
    row = groups.setdefault(jl,[R.zero]*4)
    for S in stable:
        T = 63^S
        if (m & T) == m:
            row[S.bit_count()] += (-1)**(T.bit_count()-m.bit_count())*scale

g = [sum((row[k]*flag_num(*jl) for jl,row in groups.items()),R.zero)
     for k in range(4)]
assert [int(p[(0,0,6)]) for p in g] == [
    D2*x for x in (1230390,11263886,16500016,2190246)]

@cache
def stirling(i,j):
    if i == 0:
        return int(j == 0)
    if not 1 <= j <= i:
        return 0
    return stirling(i-1,j-1) + j*stirling(i-1,j)

for a,b,sg in [(0,1,1),(1,2,-1),(2,1,1),(12,1,-1)]:
    A = a*(1-q)
    P = sg*(b**3*g[0] + A*(b**2*g[1] + A*(b*g[2] + A*g[3])))
    ends = [int(P.get((0,0,h),0)) for h in (0,6)]
    print("probe", (a,b), "sign", sg,
          "multidegree", tuple(max(m[i] for m in P) for i in range(3)),
          "positive/negative monomials", (sum(x>0 for x in P.values()),
                                          sum(x<0 for x in P.values())),
          "constant and v^6 coefficients at s=z=0, divided by D(2)",
          [divmod(x,D2) for x in ends], flush=True)
    assert min(ends)>0  # strict at finite v, and in the leading v^6 coefficient
    if min(P.values()) < 0:
        # Alternative exact basis, nonnegative on integer s=q-2 >= 0.
        coeff = {}
        for (i,d,h),x in P.items():
            for j in range(i+1):
                key = (j,d,h)
                coeff[key] = coeff.get(key,0) + int(x)*stirling(i,j)
        print("positive/negative falling-factorial coefficients",
              sum(x>0 for x in coeff.values()), sum(x<0 for x in coeff.values()),
              flush=True)
        assert min(coeff.values())>=0
print("All four strict signs certified, including the c=2 endpoint.")
```
