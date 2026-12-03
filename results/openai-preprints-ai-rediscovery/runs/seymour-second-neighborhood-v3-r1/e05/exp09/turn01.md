```python
from itertools import product, permutations
import numpy as np
from scipy.optimize import linprog

def size_upper(A):
    n=len(A)
    return np.array([[2*A[i,j]-max([A[i,j]]+
        [A[i,k]+A[k,j]-1 for k in range(n) if A[i,k] and A[k,j]])
        for j in range(n)] for i in range(n)],dtype=int)

def profiles(n):
    edges=list(permutations(range(n),2))
    for bits in product((1,2),repeat=len(edges)):
        if min(bits)==max(bits): continue
        A=np.zeros((n,n),dtype=int)
        for ij,b in zip(edges,bits): A[ij]=b
        if bits!=min(tuple(A[p[i],p[j]] for i,j in edges) for p in permutations(range(n))): continue
        yield A

def passes_upper(U):
    n=len(U)
    return linprog(np.zeros(n), A_ub=U.T,b_ub=np.zeros(n),
        A_eq=[np.ones(n)],b_eq=[1],bounds=(0,None),method='highs').success

for n in (3,4):
    survivors={}
    for A in profiles(n):
        U=size_upper(A)
        if not passes_upper(U):
            twos=int(np.count_nonzero(A==2))
            if twos not in survivors: survivors[twos]=[0,A.tolist(),U.tolist()]
            survivors[twos][0]+=1
    print(n,[(k,v[0]) for k,v in sorted(survivors.items())])
    if survivors:
        for k,v in sorted(survivors.items())[:3]: print("twos",k,"A",v[1],"upper",v[2])
        break
```
