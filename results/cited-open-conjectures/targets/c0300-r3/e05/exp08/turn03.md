```python
from fractions import Fraction as Q
from itertools import product
from math import lcm
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Splice a closed 2-walk and a closed 3-walk at a common right mask.
# After a uniform rotation, a mixture covering 2/5 separately on both
# walks covers 2/5 on every ring of length 3+2k.
V = [1,2,3,4,5,6,7,9,10,11,12,13,14,15]
L, R = [1,7], [10,14]
edges = [(a,b) for i in range(8)
         for a,b in [(i,(i+1)%8),(i,8+i),(8+i,8+(i+2)%8)]
         if a in V and b in V]
def trace(a, P):
    return sum(((a >> v) & 1) << j for j,v in enumerate(P))
masks = [a for a in range(1<<16) if not a & 257 and
         all(not ((a >> u) & (a >> v) & 1) for u,v in edges)]
B = np.array([[(a >> v) & 1 for v in V] for a in masks])
cells = [[np.array([j for j,a in enumerate(masks)
                    if trace(a,R)==t and not (s & trace(a,L))])
          for t in range(4)] for s in range(4)]
def walks(w, m):
    scores = np.einsum('ij,j->i', B, w)
    arg = [[c[scores[c].argmax()] for c in row] for row in cells]
    best = []
    for s in range(4):
        options = []
        for mid in product(range(4), repeat=m-1):
            states = (s,)+mid+(s,)
            path = tuple(arg[a][b] for a,b in zip(states, states[1:]))
            options.append((sum(scores[j] for j in path),path))
        best.append(max(options))
    return best

patterns = {}
def add(path2,path3):
    key = tuple(np.r_[3*B[list(path2)].sum(axis=0),2*B[list(path3)].sum(axis=0)])
    patterns.setdefault(key, (tuple(masks[j] for j in path2),tuple(masks[j] for j in path3)))
add((0,0),(0,0,0))
for step in range(600):
    keys = list(patterns)
    A = np.array(keys)
    sol = linprog([0]*28+[1], A_ub=np.c_[A,-np.ones(len(A))], b_ub=np.zeros(len(A)),
                  A_eq=[[1]*28+[0]], b_eq=[1], method="highs-ds")
    assert sol.success
    twos, threes = walks(3*sol.x[:14],2), walks(2*sol.x[14:28],3)
    if max(t[0]+u[0] for t,u in zip(twos,threes)) <= sol.fun + 1e-8:
        break
    n0 = len(patterns)
    for (_,t),(_,u) in zip(twos,threes):
        add(t,u)
    assert len(patterns)>n0
else:
    raise RuntimeError("cut limit")
dual = -sol.ineqlin.marginals
p = [Q(float(x)).limit_denominator(10**7) for x in dual]
assert all(x>=0 for x in p) and sum(p)==1
coverage = min(sum(p[j]*int(A[j,i]) for j in range(len(p))) for i in range(28))/6
print("joint padding coverage",coverage,"cuts",len(patterns),"support",sum(x>0 for x in p),flush=True)

if coverage >= Q(2,5):
    # First try replacing the rational distribution by a few equiprobable words.
    for den in (5,10,15,20):
        if den >= lcm(*(x.denominator for x in p)):
            break
        res = milp(np.zeros(len(A)), integrality=np.ones(len(A)),
                   bounds=Bounds(0,den),
                   constraints=LinearConstraint(np.vstack((np.ones(len(A)),A.T)),
                                                [den]+[12*den//5]*28,
                                                [den]+[np.inf]*28),
                   options={"time_limit":5})
        if res.x is not None:
            nums = np.rint(res.x).astype(int)
            if min(nums)>=0 and sum(nums)==den and min(nums@A)*5>=12*den:
                p = [Q(int(x),den) for x in nums]
                break
    den = lcm(*(x.denominator for x in p))
    cov2,cov3 = [0]*14,[0]*14
    print("multiplicity denominator",den)
    for k,prob in zip(keys,p):
        if not prob:
            continue
        mult = int(den*prob)
        words = patterns[k]
        anchor = trace(words[0][-1],R)
        assert trace(words[1][-1],R)==anchor
        for word,cov in zip(words,(cov2,cov3)):
            for prev,cur in zip(word[-1:]+word[:-1],word):
                assert cur in masks and not (trace(prev,R)&trace(cur,L))
                for i,v in enumerate(V):
                    cov[i] += mult*((cur>>v)&1)
        print(mult,*(','.join(format(a,'04x') for a in word) for word in words))
    print("unscaled coverage counts on 2 and 3 blocks:",cov2,cov3)
    assert min(cov2)*5 >= 4*den and min(cov3)*5 >= 6*den
```
