```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
import numpy as np
from scipy.optimize import linprog

# Enumerate all contents at once. A state's value is its list of paths if
# there are at most three; None means at least four, never exactly three.
def all_contents(gaps, w):
    n = len(gaps)+1
    states = {((w,w,w),(w,0,0,0)): [()]}
    for i,g in enumerate(gaps,1):
        next_states = {}
        choices = {}
        for (prev,used),paths in states.items():
            if w > g+prev[2]:
                continue
            if prev not in choices:
                choices[prev] = [
                    ((x,y,z),(x,y-x,z-y,w-z))
                    for x in range(min(g,w)+1)
                    for y in range(x,min(g+prev[0],w)+1)
                    for z in range(y,min(g+prev[1],w)+1)]
            a,b,c,d = used
            for prefix,(ones,twos,threes,fours) in choices[prev]:
                if twos>a-b or threes>b-c or fours>c-d:
                    continue
                new = (a+ones,b+twos,c+threes,d+fours)
                last = i==n-1
                key = (None if last else prefix,new)
                old = next_states.get(key,())
                if old is None:
                    continue
                if paths is None or len(old)+len(paths)>=4:
                    next_states[key] = None
                else:
                    ext = () if last else prefix[:min(i,3)]
                    next_states[key] = list(old)+[p+ext for p in paths]
        states = next_states
    return {mu:paths for (_,mu),paths in states.items()}

# Integer slack matrix of the full real LR polytope. Free variables are
# the first three letter-prefix lengths in each nonfinal row, omitting
# prefixes already forced to w by ballotness. Eliminate the last row
# by the content margins. Parameters are (w, gaps..., mu1,mu2,mu3).
@cache
def inequalities(n):
    dim = 3*n-9
    I = np.eye(dim+n+3,dtype=np.int64)
    zero = 0*I[0]
    W = I[dim]
    rows = []
    idx = 0
    for i in range(n-1):
        k = min(i,3)
        rows.append([zero,*I[idx:idx+k],*([W]*(3-k)),W])
        idx += k
    assert idx==dim
    rows.append([zero,*[sum(I[dim+n:dim+n+j],zero)-
                        sum((r[j] for r in rows),zero) for j in (1,2,3)],W])
    constraints = []
    used = [zero]*4
    for i,row in enumerate(rows):
        counts = [row[j+1]-row[j] for j in range(4)]
        constraints.extend(counts)
        constraints.extend(used[j-1]-used[j]-counts[j] for j in (1,2,3))
        if i:
            constraints.extend(I[dim+i]+rows[i-1][j-1]-row[j] for j in (1,2,3,4))
        used = [p+q for p,q in zip(used,counts)]
    mat = np.array(constraints)
    return mat[:,:dim],mat[:,dim:]

def rank_mod(rows,p=101):
    basis = {}
    for r in rows:
        a = list(r)
        for j in range(len(a)):
            t = a[j]%p
            if not t:
                continue
            if j not in basis:
                basis[j] = [(x*pow(t,-1,p))%p for x in a]
                break
            a = [(x-t*y)%p for x,y in zip(a,basis[j])]
    return len(basis)

@cache
def forced_hull(rows, codim):
    if rank_mod(rows)<codim:
        return False
    # Certify a strictly positive linear dependence of all the normals of
    # inequalities tight at the three-point barycenter. This makes every
    # such inequality an equality on the entire feasible polytope.
    if not rows:
        return True
    F = np.array(rows,dtype=float).T
    lp = linprog(np.ones(len(rows)),A_eq=F,b_eq=-F.sum(axis=1),
                 bounds=(0,None),method="highs")
    if not lp.success:
        return False
    coeff = [1+Fraction(float(z)).limit_denominator(10000) for z in lp.x]
    assert min(coeff)>0 and all(sum(k*v for k,v in zip(coeff,col))==0
                                 for col in zip(*rows))
    return True

def certify(gaps,w,mu,paths):
    n = len(gaps)+1
    A,C = inequalities(n)
    V = np.array(paths)
    S = A@V.T + (C@np.array((w,*gaps,*mu[:3])))[:,None]
    assert S.min()>=0 and len(set(paths))==3
    mid = next((i for i in range(3) if np.array_equal(
        2*V[i],V[(i+1)%3]+V[(i+2)%3])),None)
    h = 2 if mid is None else 1
    T = A[np.all(S==0,axis=1)]
    normals = tuple(sorted({tuple(map(int,r)) for r in T if np.any(r)}))
    if not forced_hull(normals,A.shape[1]-h):
        return "unresolved-hull"
    if mid is None:
        # Each of the three sides must be a supporting line. An integral
        # triangle with just three lattice points is relatively unimodular.
        if all(np.any((S[:,i]>0)&(S[:,(i+1)%3]==0)&(S[:,(i+2)%3]==0))
               for i in range(3)):
            return "triangular"
    elif all(np.any((S[:,i]==0)&(S[:,mid]>0)) for i in range(3) if i!=mid):
        return "linear"
    return "unresolved-edges"

old = {(5,"double"):(0,22),(5,"triple"):(17,23),
       (6,"double"):(0,0),(6,"triple"):(14,48)}
for n in (5,6):
    for band in ("triple","double"):
        laws, subset, base = Counter(),Counter(),Counter()
        examples = {}
        for p,q in product(range(1,4),repeat=2):
            gaps = tuple((p,q)[i%2] for i in range(n-1))
            for w in range(max(p,q)+1,p+q+min(p,q)+1):
                if (w>p+q)!=(band=="triple"):
                    continue
                base["shapes"] += 1
                support = all_contents(gaps,w)
                base["positive triples"] += len(support)
                for mu,paths in support.items():
                    if paths is None or len(paths)!=3:
                        continue
                    law = certify(gaps,w,mu,paths)
                    laws[law] += 1
                    smallmax = 2*w+(n-2)*min(w,p+q)
                    if smallmax-sum(mu[:2]) in (0,1):
                        subset[law] += 1
                    examples.setdefault(law,(p,q,w,mu,paths))
        print(n,band,dict(base),"all c1=3",dict(laws),
              "excess 0/1",dict(subset),flush=True)
        for law,ex in examples.items():
            if law.startswith("unresolved"):
                print("uncertified example",law,ex,flush=True)
        assert sum(subset.values())==sum(old[n,band])
print("cached exact hull tests",forced_hull.cache_info(),flush=True)
```
