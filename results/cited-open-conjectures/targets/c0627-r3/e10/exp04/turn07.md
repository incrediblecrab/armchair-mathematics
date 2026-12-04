```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np
from scipy.optimize import linprog

# Bound the actual indexed count, not just the size of an avoiding code.
# Translate the singleton to zero. A doubled-site codeword with p ones
# and q twos contributes 2^p exactly when p+2q is 20 or 21.
def indexed(p, q):
    return (1 << p) if p+2*q in (20,21) else 0

@lru_cache(None)
def characters(n):
    types = [(a,b) for a in range(n+1) for b in range(n-a+1)]
    K = np.zeros((len(types),len(types),2), dtype=np.int64)
    for j,(i,k) in enumerate(types):
        poly = {(0,0):(1,0)}
        for e in [0]*(n-i-k)+[1]*i+[2]*k:
            nxt = defaultdict(lambda:[0,0])
            for (a,b),(x,y) in poly.items():
                roots = ((x,y),(-y,x-y),(y-x,-x))
                for key,(z,w) in (((a,b),roots[0]),((a+1,b),roots[e]),
                                    ((a,b+1),roots[-e])):
                    nxt[key][0] += z
                    nxt[key][1] += w
            poly = nxt
        K[:,j,:] = [poly[h] for h in types]
    return types,K

def bound(m,t):
    # The translated doubled-site kernel has dimension >=10. D(C_3^(r+1))
    # forces a Boolean word v of weight t divisible by 3. Choose a dimension
    # 10 subcode containing v. On a cap, t=3 is impossible.
    A,K = characters(t)
    B,J = characters(m-t)
    idxA = {p:i for i,p in enumerate(A)}
    idxB = {p:i for i,p in enumerate(B)}
    def images(i,j,k,l):
        z = t-i-j
        for a,b in ((i,j),(z,i),(j,z)):
            yield a,b,k,l
            yield b,a,l,k
    def cap_ok(i,j,k,l):
        p,q = i+k,j+l
        return p+q==0 or p+q+int((p+2*q)%3!=0)>=4

    reps, costs = [], []
    for (i,j),(k,l) in product(A,B):
        o = list(images(i,j,k,l))
        if o[0]==min(o) and all(cap_ok(*v) for v in o):
            reps.append(o[0])
            costs.append(sum(indexed(a+c,b+d) for a,b,c,d in o))
    assert reps[0]==(0,0,0,0)
    dual = [(i,j,k,l) for (i,j),(k,l) in product(A,B)
            if (i+2*j)%3==0 and (i,j,k,l)!=(0,0,0,0)
            and (i,j,k,l)<=(j,i,l,k)]
    f = np.array([idxA[p[:2]] for p in dual])
    g = np.array([idxB[p[2:]] for p in dual])
    h = np.array([idxA[p[:2]] for p in reps])
    e = np.array([idxB[p[2:]] for p in reps])
    x,y = K[f[:,None],h].transpose(2,0,1)
    z,w = J[g[:,None],e].transpose(2,0,1)
    H = 2*x*z-x*w-y*z-y*w
    D = H[:,0]
    assert all(int(v)==2*comb(t,i)*comb(t-i,j)*comb(m-t,k)*comb(m-t-k,l)
               for v,(i,j,k,l) in zip(D,dual))

    # x_j = orbit mass / 3. Then x_0=1, sum x=3^9, Hx>=0 by character
    # orthogonality, and costs.x = 2*N21 on the subcode.
    rest = 3**9-1
    res = linprog(costs[1:], A_ub=-H[:,1:]/D[:,None],
                  b_ub=np.ones(len(D)), A_eq=np.ones((1,len(reps)-1)),
                  b_eq=[rest],bounds=(0,None),method="highs")
    assert res.success, res.message
    # Use the solver only to suggest nonnegative integer multipliers.
    # Subtracting bH gives a certified lower bound term by term.
    den = 10**15
    b = [max(0,round(float(a)*den/int(d)))
         for a,d in zip(-res.ineqlin.marginals,D)]
    residual = [den*c-sum(u*int(v) for u,v in zip(b,col) if u)
                for c,col in zip(costs,H.T)]
    alpha = min(residual[1:])
    num = residual[0]+rest*alpha
    lb = -((-num)//(2*den))
    print("m",m,"Boolean weight",t,"allowed type orbits",len(reps),
          "zero-orbit residual",residual[0],"min other residual",alpha,
          "exact N21 lower bound",lb,flush=True)
    return lb

for m in (16,17):
    bounds = [bound(m,t) for t in (6,9,12,15)]
    print("rank",m-10,"length",2*m+1,
          "uniform indexed lower bound over all cap lifts",min(bounds),flush=True)
```
