```python
from itertools import combinations, product
from fractions import Fraction
from math import gcd, lcm, prod
from functools import reduce
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Independently verify the fixed fallback rules from turn 4 against EVERY
# cut, without the cut-pruning shortcut or any floating-point exclusion.
E = list(combinations(range(6), 2))
I = np.array([[int(v in e) for e in E] for v in range(6)], dtype=np.int64)
D = I[:-1] - I[1:]  # D@m <= 0 after sorting vertices by degree
cuts = [''.join(t) for t in product('012', repeat=6)]
zero = (0,)*17

def row(k, profile, cut):
    d = tuple(map(int,profile))
    A,B,R = [set(i for i,t in enumerate(cut) if t==a) for a in '120']
    s = sum(d[i] for i in B)-sum(d[i] for i in A)
    c = tuple(int(i in B and j not in A)+int(j in B and i not in A) for i,j in E)
    r = len(R)
    # At most 9-k missing edges. Min missing for h components on r
    # vertices is choose(r,2)-choose(r-h+1,2).
    H = max([0]+[h for h in range(1,r+1)
                  if r*(r-1)//2-(r-h+1)*(r-h)//2 <= 9-k])
    if not B:
        H = min(H,sum(d[i]%2 for i in R))
    return c+(-s,s+H-2)

def run(k, w0, first, fallback):
    O = []
    for c in cuts:
        r = row(k, first, c)
        if c in fallback:
            O.extend((r,row(k,fallback[c],b)) for b in cuts)
        else:
            O.append((zero,r))
    O=np.array(O,dtype=np.int64)
    assert np.abs(O).max() < 32

    # t=(L,y_1,...,y_5,a,b) are nonnegative inequality multipliers.
    # Combine the total lower bound, sorted-degree bounds, and the two
    # rejecting-cut rows. Minimize each edge term over 0 <= m_e <= w.
    def covers(t, obs):
        L,*ys,a,b = map(int,t)
        assert 0<=min(t) and max(t)<10**6
        g = np.array(ys)@D-L+a*obs[:,0,:15]+b*obs[:,1,:15]
        h = (k+5)*L+a*obs[:,0,15]+b*obs[:,1,15]+np.minimum(g,0).sum(axis=1)
        rhs = -k*L+a*obs[:,0,16]+b*obs[:,1,16]
        return (h>=0)&(w0*h>rhs)

    pools=[]
    def pool(cap):
        T=np.array(sorted(product(range(cap+1),repeat=8),key=lambda t:(sum(t),t)),
                   dtype=np.int64)
        return T,T[:,1:6]@D-T[:,0,None]

    def findsmall(o, T, g0):
        L,a,b=T[:,0],T[:,6],T[:,7]
        g=g0+a[:,None]*o[0,:15]+b[:,None]*o[1,:15]
        h=(k+5)*L+a*o[0,15]+b*o[1,15]+np.minimum(g,0).sum(axis=1)
        rhs=-k*L+a*o[0,16]+b*o[1,16]
        ix=np.flatnonzero((h>=0)&(w0*h>rhs))
        return tuple(map(int,T[ix[0]])) if len(ix) else None

    def discover(o):
        for cap in (2,3):
            if len(pools)<cap-1:
                pools.append(pool(cap))
            t=findsmall(o,*pools[cap-2])
            if t is not None:
                return t
        # Optional certificate discovery only; covers() must check the result.
        base=[tuple(int(i==j) for i in range(15))+(-1,0) for j in range(15)]
        base+=[(-1,)*15+(k+5,-k)]
        base += [tuple(map(int,v))+(0,0) for v in D]
        base += [(0,)*15+(-1,-w0)]
        H=np.array(base+list(map(tuple,o)))
        z=linprog([0]*16+[1],A_ub=np.column_stack((H[:,:-1],-np.ones(len(H)))),
                  b_ub=H[:,-1],bounds=(0,None),method="highs")
        assert z.success and z.fun>1e-8
        ix=[15,16,17,18,19,20,22,23]
        f=[Fraction(max(0.,float(-z.ineqlin.marginals[i]))).limit_denominator(10**6) for i in ix]
        den=lcm(*(x.denominator for x in f))
        t=[int(den*x) for x in f]
        div=reduce(gcd,t)
        return tuple(x//div for x in t)

    todo=np.arange(len(O))
    certs=[]
    while len(todo):
        t=discover(O[todo[0]])
        ok=covers(t,O[todo])
        assert ok[0]
        certs.append(t)
        todo=todo[~ok]

    # Recheck the entire proof, using only small integer operations.
    masks=np.array([covers(t,O) for t in certs])
    todo=np.ones(len(O),dtype=bool)
    used=[]
    while todo.any():
        i=int(masks[:,todo].sum(axis=1).argmax())
        assert (todo & masks[i]).any()
        used.append(certs[i])
        todo &= ~masks[i]
    bounds=tuple(map(int,np.max(used,axis=0)))
    print("k",k,"first-cut exclusions",729-len(fallback),
          "joint-cut exclusions",729*len(fallback),"verified",len(O),
          "multiplier vectors",len(used),"coordinate maxima",bounds,
          "enumerable box size",prod(x+1 for x in bounds),flush=True)
    if len(used)<=80 and max(bounds)<=9:
        print("integer certificates (L,y1,...,y5,a,b):",
              ' '.join(''.join(map(str,t)) for t in sorted(used)),flush=True)

run(6,4,'222222',{'200000':'122223'})
run(5,8,'112222',{'111222':'122122','112122':'121222','112212':'121222',
                   '112220':'121222','112221':'121222','200000':'022222'})
```
