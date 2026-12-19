```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

def digits(n,r):
    return (np.arange(n)[:,None] // (3**np.arange(r)) % 3).astype(np.int16)

P = digits(9,2)
gl = [tuple(((P @ [[a,b],[c,d]] % 3) @ [1,3]).tolist())
      for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3]

def seeds(h):
    # Every spanning ten-set contains an affine frame plus two further
    # sites. Their two-dimensional affine-relation code determines them
    # up to site permutation and affine equivalence.
    m = h+3
    seen = set()
    for t in combinations_with_replacement(range(9),m):
        if t in seen:
            continue
        A = P[list(t)].T
        if np.any(A.sum(axis=1)%3) or min(np.count_nonzero(P[1:]@A%3,axis=1))<4:
            continue
        seen.update(tuple(sorted(p[i] for i in t)) for p in gl)
        for i,j in combinations(range(m),2):
            a,b = A[0,[i,j]]
            c,d = A[1,[i,j]]
            det = (a*d-b*c)%3
            if det:
                break
        rest = [k for k in range(m) if k not in (i,j)]
        frame = np.vstack((np.zeros((1,h),np.int16),np.eye(h,dtype=np.int16)))
        D = np.empty((m,h),np.int16)
        D[rest] = frame
        D[[i,j]] = (-det*np.array([[d,-b],[-c,a]]) @ A[:,rest] @ frame)%3
        assert not np.any(A@D%3)
        yield D

def run(h):
    pw = 3**np.arange(h)
    n = 3**h
    V = digits(n,h)
    add = np.zeros((n,n),np.int16)
    for j in range(h):
        add += (pw[j]*((V[:,j,None]+V[:,j])%3)).astype(np.int16)
    neg = ((-V%3)@pw).astype(np.int16)
    classes = cases = 0
    worst = np.zeros(11,np.int16)
    intervals = Counter()
    residual = {}
    needed = 21-(13-2*(7-h))  # max number of doubles needed by longest projected zero sum
    needed_lo = min(8,20-needed)

    def visit(D,Z,f):
        nonlocal cases
        if len(Z)<10-len(D):
            return
        if len(D)==9:
            # Coefficient support after multiplying by (1+z X^x)^2.
            minus,plus = add[neg[Z]],add[Z]
            H = np.zeros((len(Z),11),np.int16)
            for k in range(11):
                layer = np.broadcast_to(f[k],minus.shape).copy()
                if k:
                    layer |= f[k-1,minus]
                if k>=2:
                    layer |= f[k-2,plus]
                H[:,k] = n-np.count_nonzero(layer,axis=1)
            cases += len(Z)
            np.maximum(worst,H.max(axis=0),out=worst)
            # For each D record least a with all layers [a,20-a] full.
            last = np.max(np.where(H>0,np.arange(11),-1),axis=1)
            intervals.update(map(int,last+1))
            for z,row,l in zip(Z,H,last):
                if l>=needed_lo and int(l) not in residual:
                    residual[int(l)] = (list(map(int,D))+[int(z)],row.tolist())
            return
        for i,z in enumerate(Z):
            tail = Z[i+1:]
            if len(tail)<9-len(D):
                break
            tail = tail[~np.isin(neg[add[z,tail]],D)]
            if len(tail)<9-len(D):
                continue
            g = f.copy()
            g[1:] |= f[:-1][:,add[neg[z]]]
            g[2:] |= f[:-2][:,add[z]]
            visit(D+[int(z)],tail,g)

    for D0 in seeds(h):
        classes += 1
        D = list(map(int,D0@pw))
        Z = np.ones(n,bool)
        Z[D] = False
        for a,b in combinations(D,2):
            Z[neg[add[a,b]]] = False
        f = np.zeros((11,n),bool)
        f[0,0] = True
        for d in D:
            for _ in range(2):
                f[1:] |= f[:-1][:,add[neg[d]]]
        visit(D,np.flatnonzero(Z),f)
    print("h, seed classes, completed ten-site configurations:",h,classes,cases)
    if cases:
        print("worst hole counts k=0..10:",worst.tolist())
        print("central full interval [a,20-a], frequencies:",sorted(intervals.items()))
        print("13 singles in rank 7: sufficient a <=",needed_lo,
              "; certified configurations:",sum(v for a,v in intervals.items() if a<=needed_lo))
        print("one residual per failing endpoint (base-3 sites, k=0..10 holes):",residual)
    print(flush=True)

# h<=2 cannot have ten distinct sites. In rank 6 the quotient is smaller
# than in rank 7, so any universal rank-7 certificate also covers rank 6.
for h in (3,4,5):
    run(h)
```
