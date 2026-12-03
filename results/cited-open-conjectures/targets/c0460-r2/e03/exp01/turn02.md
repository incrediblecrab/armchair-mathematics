```python
from math import isqrt
import numpy as np
import sympy as sp

# Same reduced-tail family, now screening all branch-degree profiles through rank 51.
K, Q = 51, 10**8
E = 2*K-2
lo = [0] + [isqrt(Q*Q//d) for d in range(1, E+4)]
hi = [z + int(d*z*z != Q*Q) if d else 0 for d,z in enumerate(lo)]
xl = [max(0,lo[2]-z) for z in hi]
xu = [max(0,hi[2]-z) for z in lo]
s = xl[3]

b = 1/sp.sqrt(3) - sp.sqrt(2)*(1/sp.sqrt(2)-1/sp.sqrt(3))
assert (3*b > 1) == True and (4*b + sp.Rational(1,2) > 2) == True
print("degree-two root cost >=", sp.simplify(b),
      "; marks <=2 if h=1, <=3 if h=2")

# Adding a length-two rather than length-one tail at full root degree D
# costs 1/sqrt(2) - (1-1/sqrt(2))/sqrt(D) > 1/2 for D>=3.
# Thus failure implies sum of length-one attachment cost bounds <3/2.
params = [(i*Q//100, j*Q//8) for i in range(101) for j in range(17)]
alpha, mu = np.array(params, dtype=np.int64).T
def ceildiv(a,b):
    return -((-a)//b)

def budget(d,tail):
    D = d+int(tail)
    taildef = max((Q-lo[D])**2, xu[D]**2+(Q-lo[2])**2) if tail else 0
    base = ceildiv(d*xu[D]**2+taildef,Q)
    # For a direct corridor DE, 2*x_D*x_E >= 2*s*(x_D+x_E)-2*s^2.
    # Forest rank f of direct edges satisfies f >= sum deg_direct(v)/(d_v+1),
    # where d_v here is the core degree before the tail.
    stub = ceildiv(alpha*(d-1),2*(d+1)) + ceildiv(s*s-2*s*xl[D],Q)
    cost = lo[D]-ceildiv(d*hi[2]*(hi[d]-lo[D]),Q) if tail else 0
    return base+d*np.maximum(0,stub)-(alpha if tail else 0)-(mu*cost//Q)

# A core spanning tree can omit k-h+f subdivided corridors if there are h
# direct edges. Each omitted corridor supplies an unmarked interior leaf;
# the t tails supply t further leaves. Hence ell >= max(Delta,k-h+f+t).
# For each alpha, bound S minus that convex combination. mu enforces cost<3/2.
mark = 3*np.maximum(0,budget(2,True))
neg = -10**15
dp = np.full((E+1,len(params)),neg,dtype=np.int64)
dp[0] = 0
bad = {k:[] for k in range(2,K+1)}
worst = {k:(neg,None) for k in bad}
for Delta in range(3,E+4):
    opt = []
    for d,tail in ((Delta,False),(Delta-1,True)):
        w = d-2
        if 1 <= w <= E:
            val = budget(d,tail)
            opt.append((w,val))
            for e in range(w,E+1):
                np.maximum(dp[e],dp[e-w]+val,out=dp[e])
    for k in bad:
        e = 2*k-2
        eligible = [(w,val) for w,val in opt if w<=e]
        if not eligible:
            continue
        # Require a full-degree Delta vertex, not merely an upper bound Delta.
        cap = np.maximum.reduce([dp[e-w]+val for w,val in eligible])
        ub = cap+mark+3*mu//2-(Q-alpha)*Delta-alpha*k
        i = int(ub.argmin())
        z = int(ub[i])
        if z>0:
            bad[k].append(Delta)
        if z>worst[k][0]:
            worst[k] = (z,(Delta,params[i]))
print("ranks fully excluded by lifted leaf screen:",[k for k in bad if not bad[k]])
first = next((k for k in bad if bad[k]),None)
print("first inconclusive rank and full degrees:", first, bad.get(first))
for k in sorted({2,3,10,20,30,40,50,51} | ({first-1,first} if first else set())):
    if k in worst:
        print("rank",k,"worst certified upper bound on S-ell (units 1/10^8),"
              " Delta and (alpha,mu) numerators:",worst[k],
              "inconclusive degrees:",bad[k])
```
