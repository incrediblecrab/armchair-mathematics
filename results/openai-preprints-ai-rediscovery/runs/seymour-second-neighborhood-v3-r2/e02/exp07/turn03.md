```python
from itertools import product, permutations
from fractions import Fraction as Q
import random
import numpy as np
from scipy.optimize import linprog

# Compare the specified transport with exact worst-case exterior columns.
# For exterior z the set of its in-neighbors in K is some D subset of B.
# An internal predecessor i of D covers z unless i itself points to z.
def systems(R, A, B):
    K = tuple(range(len(R)))
    S = [set().union(*(R[j] for j in R[i])) - R[i] - {i} for i in K]
    L = [[int(z in R[i])-int(z in S[i]) for i in K] for z in K]
    H, J = L.copy(), L.copy()
    for mask in range(1,1<<len(B)):
        D = {b for k,b in enumerate(B) if mask>>k & 1}
        H.append([int(i in D)-int(i in A and bool(R[i]&D)) for i in K])
        J.append([int(i in D)-int(i not in D and bool(R[i]&D)) for i in K])
    return np.array(H), np.array(J)

def lp(H,dual=False):
    n = H.shape[1]
    if dual:
        s = linprog(np.ones(len(H)), A_ub=-H.T, b_ub=-np.ones(n), bounds=(0,None),method='highs')
    else:
        s = linprog(np.zeros(n), A_ub=H, b_ub=np.zeros(len(H)), A_eq=[np.ones(n)], b_eq=[1],bounds=(0,None),method='highs')
    if not s.success:
        assert s.status == 2
        return None
    x=np.array([Q(float(t)).limit_denominator(100000) for t in s.x],dtype=object)
    assert min(x)>=0
    if dual: assert min(x@H)>=1
    else: assert sum(x)==1 and max(H@x)<=0
    return x

def gen(n,d,exhaust):
    A=tuple(range(1,d+1)); B=tuple(range(d+1,n))
    pairs=[(i,j) for i in range(1,n) for j in range(i+1,n)]
    alph=[range(3)]*len(pairs)+[range(2)]*len(B)
    words = product(*alph) if exhaust else (tuple(random.choice(ts) for ts in alph) for _ in range(10000))
    for w in words:
        R=[set() for _ in range(n)]
        R[0].update(A)
        for (i,j),k in zip(pairs,w):
            if k==1:R[i].add(j)
            if k==2:R[j].add(i)
        if not set(B)<=set.union(*(R[a] for a in A)):continue
        for b,k in zip(B,w[len(pairs):]):
            if k:R[b].add(0)
        yield R,A,B

random.seed(199)
def search():
    for n,d,ex in [(5,2,True),(6,3,False),(7,4,False),(7,3,False)]:
        cnt=0
        for R,A,B in gen(n,d,ex):
            cnt+=1
            H,J=systems(R,A,B)
            # If no inner B arc, both systems coincide.
            if all(not (R[b]&set(B)) for b in B):continue
            y=lp(J)
            if y is None or lp(H) is not None:continue
            u=lp(H,True)
            print("n,d,case",n,d,cnt,"outlists",[sorted(s) for s in R])
            print("robust y",list(map(str,y)),"original Hall dual",list(map(str,u)))
            return
        print("no separation among",cnt,"balls at n,d",n,d)
search()
```
