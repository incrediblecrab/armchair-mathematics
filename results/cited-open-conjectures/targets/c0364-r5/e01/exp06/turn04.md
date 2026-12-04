```python
from itertools import accumulate, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

# Test the same hull criterion on independent fibers, not just translations
# of the seed: all ordered normalized six-part inputs in the 5-by-3 box.
n = 6
parts = [tuple(reversed(p)) + (0,)
         for p in combinations_with_replacement(range(4), n-1)]
ij = [(i,j) for j in range(2,n) for i in range(1,j)]
D = len(ij)
zero = (0,)*n

# Insert the next letter as a horizontal strip. For the LR reading word,
# its count through row r cannot exceed the previous letter's count
# strictly above row r. Keep the actual shapes, not only multiplicities.
@lru_cache(maxsize=60000)
def strips(shape,k,total,old):
    cap = [0 if r<k else total if r==0 else shape[r-1]-shape[r]
           for r in range(n)]
    tail = [sum(cap[r:]) for r in range(n+1)]
    above = (0,*accumulate(old))
    out = []
    def visit(r,left,q):
        if r==n:
            if left==0:
                out.append((tuple(a+b for a,b in zip(shape,q)),q))
            return
        hi = min(left,cap[r])
        if k:
            hi = min(hi, above[r]-(total-left))
        for z in range(max(0,left-tail[r+1]),hi+1):
            visit(r+1,left-z,q+(z,))
    visit(0,total,())
    return out

def fibers(l,m):
    ans = {}
    def visit(k,shape,old,path):
        if k==len(m) or m[k]==0:
            if shape not in ans:
                ans[shape] = [path]
            elif ans[shape] is not None:
                if len(ans[shape])==3:
                    ans[shape] = None  # four distinct tableaux already seen
                else:
                    ans[shape].append(path)
            return
        for sh,q in strips(shape,k,m[k],old):
            visit(k+1,sh,q,path+(sh,))
    visit(0,l,zero,(l,))
    return ans

def interior(path):
    return [sum(path[min(i,len(path)-1)][:j]) for i,j in ij]

def slack(t,x):
    L,U,V = [(0,*accumulate(a)) for a in t]
    H = {(0,j):L[j] for j in range(n+1)}
    H.update({(j,j):V[j] for j in range(n+1)})
    H.update({(i,n):L[n]+U[i] for i in range(n+1)})
    H.update(zip(ij,x))
    s = []
    for j in range(2,n+1):
        for i in range(1,j):
            s.extend((H[i,j]-H[i-1,j]-H[i,j-1]+H[i-1,j-1],
                      H[i-1,j-1]-H[i-1,j-2]-H[i,j]+H[i,j-1],
                      H[i,j-1]-H[i-1,j-1]-H[i+1,j]+H[i,j]))
    return np.array(s,dtype=int)

E = np.eye(D,dtype=int)
A = -np.array([slack((zero,zero,zero),e) for e in E]).T
@lru_cache(None)
def plane(rows):
    C = A[list(rows)]
    T = C.copy()%101
    rank = 0
    for j in range(D):
        hits = np.flatnonzero(T[rank:,j])
        if len(hits):
            i = rank+int(hits[0])
            T[[i,rank]] = T[[rank,i]]
            inv = pow(int(T[rank,j]),-1,101)
            T[rank+1:] = (T[rank+1:] -
                          (T[rank+1:,j:j+1]*inv%101)*T[rank])%101
            rank += 1
    if rank!=D-2:
        return False
    lp = linprog(np.ones(len(C)),A_eq=C.T,b_eq=np.zeros(D),
                 bounds=(1,None),method="highs")
    if not lp.success:
        return False
    y = [Fraction(float(t)).limit_denominator(10**6) for t in lp.x]
    assert min(y)>=1 and all(sum(int(a)*b for a,b in zip(col,y))==0
                             for col in C.T)
    return True

def outside(p,v,w,minor,s):
    j,k = np.argwhere(minor!=0)[0]
    det = int(minor[j,k])
    u = (w[k]*E[j]-w[j]*E[k])*int(np.sign(det))
    t = (v[j]*E[k]-v[k]*E[j])*int(np.sign(det))
    cuts = [(-u,0),(-t,0),(u+t,abs(det))]
    for i in range(D):
        if i not in (j,k):
            f = abs(det)*E[i]-v[i]*u-w[i]*t
            cuts.extend([(f,0),(-f,0)])
    for c,h in cuts:
        lp = linprog(-c,A_ub=A,b_ub=s,bounds=(None,None),method="highs")
        assert lp.success
        z = [Fraction(float(x)).limit_denominator(10**6) for x in lp.x]
        if sum(int(a)*b for a,b in zip(c,z))>h:
            assert all(sum(int(a)*b for a,b in zip(row,z))<=int(bnd)
                       for row,bnd in zip(A,s))
            q = lcm(*(b.denominator for b in z))
            return q, tuple(int(q*(int(x)+b)) for x,b in zip(p,z))
    return None

seed = ((3,2,1,0,0,0),(2,1,1,0,0,0),(4,3,2,1,0,0))
assert sorted(map(interior,fibers(*seed[:2])[seed[2]])) == [
    [6,7,8,8,9,10,8,9,10,10],
    [6,8,9,8,9,10,8,9,10,10],
    [7,8,9,8,9,10,8,9,10,10]]

stats = Counter()
by_size = Counter()
for l in parts:
    for m in parts:
        stats["ordered input pairs"] += 1
        for nu,paths in fibers(l,m).items():
            stats["positive LR triples"] += 1
            if paths is None or len(paths)!=3:
                continue
            P = np.array([interior(path) for path in paths])
            v,w = P[1:]-P[0]
            minor = np.outer(v,w)-np.outer(w,v)
            if not np.any(minor):
                stats["collinear triples at three (not hull-tested)"] += 1
                continue
            assert np.gcd.reduce(np.abs(minor.ravel()))==1
            s = slack((l,m,nu),P[0])
            S = s-(P-P[0])@A.T
            assert S.min()>=0
            common = tuple(np.flatnonzero(np.all(S==0,axis=0)))
            edges = all(np.any((S[i]>0)&(S[(i+1)%3]==0)&(S[(i+2)%3]==0))
                        for i in range(3))
            if edges and plane(common):
                stats["noncollinear triples certified triangular"] += 1
                by_size[sum(nu)] += 1
            else:
                print("Triple:",(l,m,nu),"base hives:",P.tolist(),
                      "outside witness (q, integral q-hive):",
                      outside(P[0],v,w,minor,s),flush=True)
                print("Counts before this fiber:",dict(stats))
                raise SystemExit
print(dict(stats))
print("Certified noncollinear triples by total size:",sorted(by_size.items()))
print("Distinct common-tight-row certificates:",plane.cache_info().currsize)
```
