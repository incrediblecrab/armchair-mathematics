```python
from itertools import permutations
from collections import Counter
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

# Colexicographic pair order makes deleting the last vertex truncate the code.
def pairs(n):
    return [(i,j) for j in range(n) for i in range(j)]

def classes(n, parents):
    ps = pairs(n)
    wt = {ij:3**k for k,ij in enumerate(ps)}
    pp = list(permutations(range(n)))
    images = np.zeros((len(ps),3,len(pp)), dtype=np.int32)
    for k,(i,j) in enumerate(ps):
        for h,p in enumerate(pp):
            a,b = p[i],p[j]
            w = wt[min(a,b),max(a,b)]
            images[k,1,h] = (1 if a<b else 2)*w
            images[k,2,h] = (2 if a<b else 1)*w
    seen = np.zeros(3**len(ps), dtype=bool)
    step = 3**len(pairs(n-1))
    idx = np.arange(len(ps))
    for ext in range(3**(n-1)):
        for parent in parents:
            c = parent + step*ext
            if seen[c]:
                continue
            digits = [(c//(3**k))%3 for k in range(len(ps))]
            orbit = np.unique(images[idx,digits,:].sum(axis=0))
            assert not seen[orbit].any()
            seen[orbit] = True
            yield c,len(orbit)
    assert seen.all()

def primitive(a):
    q = [Fraction(float(t)).limit_denominator(10**7) for t in a]
    k = lcm(*(t.denominator for t in q))
    b = [int(k*t) for t in q]
    g = reduce(gcd,b,0)
    assert g>0
    return [v//g for v in b]

def certify(n,code):
    A = np.zeros((n,n),dtype=int)
    for k,(i,j) in enumerate(pairs(n)):
        d = (code//3**k)%3
        if d:
            if d==2:
                i,j=j,i
            A[i,j]=1
    if not (np.linalg.matrix_power(np.eye(n,dtype=int)+A,n-1)>0).all():
        return None,None
    F = [list(map(int,np.flatnonzero(row))) for row in A]
    S = (A@A>0)&(A==0)
    np.fill_diagonal(S,False)
    M = A-S.astype(int)
    # Cycles with identical vertex sets have identical column costs.
    C = {}
    def dfs(s,path,used):
        for j in F[path[-1]]:
            if j==s:
                C[used]=path
            elif j>s and not (used>>j)&1:
                dfs(s,path+(j,),used|(1<<j))
    for s in range(n):
        dfs(s,(s,),1<<s)
    cycles=list(C.values())
    Y=np.array([[(mask>>i)&1 for i in range(n)] for mask in C],dtype=int)
    G=Y@M
    one=np.flatnonzero((G<=0).all(axis=1))
    if one.size:
        active=[(1,cycles[int(one[0])])]
    else:
        sol=linprog(np.zeros(len(G)),A_ub=G.T,b_ub=np.zeros(n),
                    A_eq=[np.ones(len(G))],b_eq=[1],bounds=(0,None),method="highs")
        if not sol.success:
            assert sol.status==2
            alt=linprog(np.ones(n),A_ub=-G,b_ub=-np.ones(len(G)),bounds=(0,None))
            assert alt.success
            z=primitive(alt.x)
            assert min(z)>=0 and min(G@np.array(z,dtype=object))>0
            return "obstruction",(F,z,(M@np.array(z,dtype=object)).tolist())
        active=[(t,c) for t,c in zip(primitive(sol.x),cycles) if t]
    f=np.zeros((n,n),dtype=object)
    for t,c in active:
        assert t>0 and len(c)==len(set(c))
        for i,j in zip(c,c[1:]+c[:1]):
            f[i,j]+=t
    y=f.sum(axis=1)
    assert np.all(f[A==0]==0) and sum(y)>0
    assert np.all(y==f.sum(axis=0)) and np.all(y@M<=0)
    return "one cycle" if one.size else "mixture only",active

parents=[0]
for n in range(2,7):
    reps=list(classes(n,parents))
    assert sum(m for _,m in reps)==3**len(pairs(n))
    parents=[c for c,_ in reps]
    counts=Counter()
    labeled=Counter()
    hist=Counter()
    first={}
    for c,m in reps:
        kind,cert=certify(n,c)
        if kind is None:
            continue
        counts[kind]+=1
        labeled[kind]+=m
        if kind=="obstruction":
            print("EXACT OBSTRUCTION",n,c,cert,flush=True)
            break
        if kind=="mixture only":
            hist[len(cert)]+=1
            first.setdefault(len(cert),(c,cert))
    print("order",n,"all classes",len(reps),"strong classes",dict(counts),
          "strong labeled",dict(labeled),"witness sizes among mixture-only",
          dict(hist),"examples",first,flush=True)
    if counts["obstruction"]:
        break
```
