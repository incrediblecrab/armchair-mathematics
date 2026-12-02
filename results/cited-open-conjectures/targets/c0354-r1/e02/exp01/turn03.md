```python
from math import comb, lcm
from fractions import Fraction
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.optimize import linprog

def bits(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

def members(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def K(m,t):
    e = (m-t) % 2
    return (1 << e)*sum(comb(m-e,i) for i in range((m-e-t)//2+1))

# Each row is a split-product polynomial minus the candidate polynomial.
# A convex combination with all coefficients nonnegative proves the bound.
def covered(D):
    if (D >= 0).all(axis=1).any():
        return True
    if (D.max(axis=0) < 0).any():
        return False
    rows = D.tolist()
    for i,a in enumerate(rows):
        for b in rows[:i]:
            ln,ld,hn,hd = 0,1,1,1
            for x,y in zip(a,b):
                if x < 0 and y < 0:
                    break
                if y < 0 and (-y)*ld > ln*(x-y):
                    ln,ld = -y,x-y
                if x < 0 and y*hd < hn*(y-x):
                    hn,hd = y,y-x
                if ln*hd > hn*ld:
                    break
            else:
                return True
    # The LP only proposes multipliers; verify them with Python integers.
    t = len(rows)
    scale = np.maximum(1,np.abs(D).max(axis=0))
    res = linprog(np.zeros(t), A_ub=-(D/scale).T, b_ub=np.zeros(D.shape[1]),
                  A_eq=np.ones((1,t)), b_eq=[1], bounds=(0,1), method="highs")
    if not res.success:
        return False
    f = [Fraction(float(x)).limit_denominator(10**7) for x in res.x]
    den = lcm(*(x.denominator for x in f))
    w = [int(x*den) for x in f]
    return (min(w)>=0 and sum(w)>0 and
            all(sum(v*x for v,x in zip(w,col))>=0 for col in zip(*rows)))

def test(s, deadline):
    d = s//2
    Z = 1<<s
    zrange = np.arange(Z)
    T = np.zeros((Z,s+1),np.int16)
    H = np.zeros((Z,Z),np.int16)
    for j in range(1,s+1):
        col = T[:,j] = T[:,j-1] + ((zrange>>(j-1))&1)
        np.maximum(H,col[:,None]+col[None,:]-j,out=H)
    L = H+s-T[:,-1,None]-T[None,:,-1]
    types = [(z,u,v) for z in range(Z) for u in range(int(H[z,z])//2+1)
             for v in range(int(L[z,z])//2+1)]
    zs,us,vs = np.array(types,np.int16).T
    groups = {}
    for i,(z,u,v) in enumerate(types):
        row = bits((H[z,zs]>=us+u)&(L[z,zs]>=vs+v))
        assert (row>>i)&1
        groups.setdefault(row,[]).append(i)
    del H,L
    rows = list(groups)
    N,C = len(types),len(rows)
    reps = np.array([groups[r][0] for r in rows])
    adj = [bits(np.unpackbits(np.frombuffer(r.to_bytes((N+7)//8,"little"),np.uint8),
                              bitorder="little")[reps]) for r in rows]
    full = (1<<C)-1
    bad = [full^a for a in adj]
    drop = [sum(1<<j for j in members(a) if not (adj[j]&bad[i]))
            for i,a in enumerate(adj)]

    # Coefficient (u,v) multiplies binom(p,u)*binom(q,v).
    powers = [(u,v) for u in range(d+1) for v in range(d+1-u)]
    ix = {a:i for i,a in enumerate(powers)}
    idx = np.array([ix[u,v] for _,u,v in types])
    coeff = np.array([np.bincount(idx[groups[r]],minlength=len(ix)) for r in rows],
                     dtype=np.int64)
    products = []
    for a in range(d+1):
        b = d-a
        j = 2*a
        h = s-2*b
        ok = (T[zs,j]>=us+a) & (2*b-T[zs,s]+T[zs,h]>=vs+b)
        products.append(np.bincount(idx[ok],minlength=len(ix)))
    products = np.array(products,dtype=np.int64)

    def vals(p,q):
        return [comb(p,u)*comb(q,v) for u,v in powers]

    probes = [(2,2),(2,3),(3,2),(7,19),(19,7),(24,24),(100,100),(2,100)]
    M0 = np.array([vals(p,q) for p,q in probes],np.int64).T
    P0 = (products@M0).max(axis=0)
    for i,(p,q) in enumerate(probes):
        assert int(P0[i]) == max(K(p+j,p)*K(q+s-j,q) for j in range(s+1))
        assert int(coeff.sum(axis=0)@M0[:,i]) == sum(
            comb(p+q+s,min(j,s-j)) for j in range(s+1))

    # Cover the unbounded integer quadrant in (p,q), not just a larger grid.
    # Vandermonde shifts the binomial basis to p-B,q-B, both nonnegative.
    domains = []
    for B in (2,8,24):
        U = np.array([[comb(B,u-i)*comb(B,v-j) if i<=u and j<=v else 0
                       for i,j in powers] for u,v in powers],np.int64)
        if B == 2:
            domains.append((B,U,products@U,None))
            continue
        R = 8*B+32
        grid = ([(p,q) for p in range(2,B) for q in range(2,R)] +
                [(p,q) for q in range(2,B) for p in range(B,R)])
        G = np.array([vals(p,q) for p,q in grid],np.int64).T
        # The remaining strips have one coordinate fixed < B and the other >= R.
        strips = []
        for h in range(2,B):
            for swap in (False,True):
                strips.append([[comb(h,v if swap else u)*comb(R,(u if swap else v)-j)
                                if j <= (u if swap else v) else 0 for j in range(d+1)]
                               for u,v in powers])
        A = np.array(strips,np.int64).transpose(1,0,2).reshape(len(ix),-1)
        DA = (products@A).reshape(d+1,-1,d+1)
        domains.append((B,U,products@U,(G,(products@G).max(axis=0),A,DA)))

    # s<=11: all coefficients and evaluations above fit signed int64.
    # Bound even the unrestricted sum of the class polynomials at the
    # largest translation/evaluation argument (also bounds each difference).
    top = coeff.sum(axis=0).tolist()
    assert sum(c*comb(512,u)*comb(512,v) for c,(u,v) in zip(top,powers)) < 2**62

    @lru_cache(maxsize=50000)
    def bound(key):
        poly = np.array(key,np.int64)
        if np.any(poly@M0 > P0):
            return 0
        for B,U,DU,extra in domains:
            if not covered(DU-poly@U):
                continue
            if extra is not None:
                G,PG,A,DA = extra
                if np.any(poly@G > PG):
                    continue
                stripdiff = DA-(poly@A).reshape(-1,d+1)
                if not (stripdiff>=0).all(axis=2).any(axis=0).all():
                    continue
            return B
        return 0

    stack = [full]
    nodes = hard = 0
    prunes = {2:0,8:0,24:0}
    hard_examples = []
    while stack and monotonic()<deadline:
        S = stack.pop()
        nodes += 1
        mask = np.unpackbits(np.frombuffer(S.to_bytes((C+7)//8,"little"),np.uint8),
                             bitorder="little",count=C).view(np.bool_)
        poly = coeff[mask].sum(axis=0)
        anchor = bound(tuple(poly.tolist()))
        if anchor:
            prunes[anchor] += 1
            continue
        best = (-1,-1)
        branch = None
        for i in members(S):
            incompatible = S&bad[i]
            if incompatible:
                omitted = S&drop[i]
                a,b = incompatible.bit_count(),omitted.bit_count()
                score = min(a,b),max(a,b)
                if score>best:
                    best,branch = score,(incompatible,omitted)
        if branch:
            stack.extend(S^x for x in branch)
        else:
            hard += 1
            if len(hard_examples)<2:
                hard_examples.append([(k,c) for k,c in zip(powers,poly.tolist()) if c])
            gap = poly@M0-P0
            if gap.max()>0:
                i = int(gap.argmax())
                print("CANDIDATE needing independent pair verification",s,probes[i],
                      "P",int(P0[i]),"gain",int(gap[i]),"types",
                      [types[k] for j in members(S) for k in groups[rows[j]]],flush=True)
                return True
    print("slack",s,"profiles/classes",N,C,"nodes",nodes,"pruned by anchor",prunes,
          "uncertified clique leaves",hard,"pending branches",len(stack),
          "ALL integer p,q>=2 EXCLUDED" if not hard and not stack else "NOT a universal exclusion",
          "uncertified examples",hard_examples,flush=True)
    return False

end = monotonic()+265
for s,budget in [(5,12),(7,32),(9,76),(11,140)]:
    if monotonic()>=end or test(s,min(end,monotonic()+budget)):
        break
```
