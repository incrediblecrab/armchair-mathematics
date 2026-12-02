```python
from math import prod
from functools import cache
from sympy import ZZ
from sympy.polys.rings import ring

# Direct polynomial certificate for all q >= 2, n >= 7, c >= 2.
# q = 2+s, Y = q^7(1+z), q^w = W/L, U = q^(2-c) = v/(1+v).
R, s, z, v = ring("s,z,v", ZZ)
q, L = 2+s, 1+v
Q = [q**i for i in range(8)]
Y, W = Q[7]*(1+z), Q[5]*(1+z)*v

def product(factors):
    return prod(factors, start=R.one)

den = {(i,j): product(Q[j]-Q[h] for h in range(i,j))
       for j in range(1,7) for i in range(j)}
D = den[0,6]
D2 = int(D[(0,0,0)])

@cache
def flag_num(j,l):
    if j == 0:
        return L**6
    full = product((Y-Q[h])*L for h in range(j))
    removed = product(W-Q[h]*L for h in range(j))
    return (full-removed)*L**(6-j)*product(Y-Q[h] for h in range(j,l))

groups = {}
stable = [S for S in range(32) if not S & (S<<1)]
for m in range(64):
    r = [i+1 for i in range(6) if m & (1<<i)]
    jl = (r[0],r[-1]) if r else (0,0)
    scale = D.exquo(product(den[i,j] for i,j in zip([0]+r,r)))
    row = groups.setdefault(jl,[R.zero]*4)
    for S in stable:
        T = 63^S
        if (m & T) == m:
            row[S.bit_count()] += (-1)**(T.bit_count()-m.bit_count())*scale

g = [sum((row[k]*flag_num(*jl) for jl,row in groups.items()),R.zero)
     for k in range(4)]
assert [int(p[(0,0,6)]) for p in g] == [
    D2*x for x in (1230390,11263886,16500016,2190246)]

for a,b,sg in [(0,1,1),(1,2,-1),(2,1,1),(12,1,-1)]:
    # sg * b^3 * D * (1+v)^6 * Gamma(-(q-1)*a/b).
    P = sg*sum((b**(3-k)*(a*(1-q))**k*g[k] for k in range(4)),R.zero)
    ends = [int(P.get((0,0,h),0)) for h in (0,6)]
    print("probe", (a,b), "sign", sg,
          "multidegree", tuple(max(m[i] for m in P) for i in range(3)),
          "positive/negative terms", (sum(x>0 for x in P.values()),
                                      sum(x<0 for x in P.values())),
          "constant and v^6 coefficients at s=z=0", ends, flush=True)
    # First endpoint handles all finite v; second handles c=2 (v=infinity).
    print("coefficient certificate:", min(P.values())>0 and min(ends)>0,
          flush=True)
```
