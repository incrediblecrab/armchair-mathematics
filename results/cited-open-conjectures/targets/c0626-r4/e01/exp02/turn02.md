```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

# Recheck the pump failures among the 9^2 signed twists alone.
H = range(9)
U = (1,2,3,6)
def hsum(m,v):
    return sum(a*(b%3) for a,b in zip(m,v))%3 + 3*(sum(a*(b//3) for a,b in zip(m,v))%3)
def neg(v):
    return (-v)%3 + 3*((-(v//3))%3)
choices = [[] for _ in H]
for m in product(range(3),repeat=4):
    choices[hsum(tuple(-i for i in m),U)].append(m)
M = np.array(choices,dtype=np.int16)
L = M.sum(axis=2).astype(np.uint64)
v = np.array([(x,neg(x),y,neg(y)) for x,y in product(H,repeat=2)],dtype=np.int16)
out = np.einsum('ijc,bc->bij',M,v%3)%3 + 3*(np.einsum('ijc,bc->bij',M,v//3)%3)
bat = np.arange(len(v))[:,None]
plusmark = [(s%3+1)%3+3*(s//3) for s in H]
D = np.broadcast_to(np.eye(9,dtype=np.uint64),(len(v),9,9)).copy()
for h in range(1,10):
    E = np.zeros_like(D)
    for j in range(9):
        E |= D[bat,out[:,:,j],:] << L[None,:,j,None]
    D = E
    if h==5:
        good = (((D[:,H,H]>>21)|(D[:,plusmark,H]>>20))&1).astype(bool)
pump = ((D[:,H,H]>>36)&1).astype(bool)
print("signed twist pump failures (compare 36 among all twists):",int((~(pump&good).any(axis=1)).sum()))
# Signed twists are +/- pairs of columns of a square 2h by 2h map A.
# Per +/- pair, length 2 realizes every residue, and length 3 realizes
# either nonzero residue. If A is onto, represent -mark with all lengths
# 2. If singular, represent a nonzero kernel vector with one length 3.

# Scalar templates (a,b) mean a*e_i+b*e_{i+1}; fix one (1,0).
T = list(product(range(3),repeat=2))
marks = T
Bc = 12
stats,base,marginals = Counter(),Counter(),Counter()
bad = []
for rem in combinations_with_replacement(T,3):
    w = ((1,0),)+rem
    edges = [set() for _ in range(3)]
    for m in product(range(2),repeat=4):
        s = -sum(i*t[0] for i,t in zip(m,w))%3
        t = sum(i*t[1] for i,t in zip(m,w))%3
        edges[s].add((t,sum(m)))
    D = [[[int(s==t) for t in range(3)] for s in range(3)]]
    for j in range(9*Bc):
        old = D[-1]
        new = [[0]*3 for _ in range(3)]
        for s in range(3):
            for t,l in edges[s]:
                for z in range(3):
                    new[s][z] |= old[t][z]<<l
        D.append(new)
    def mask(r,c,d):
        u=m=0
        for s in range(3):
            if (D[r][s][s]>>(2*r+1))&1:
                u |= 1<<s
            for t,l in edges[(s+c)%3]:
                if (D[r-1][(t+d)%3][s]>>(2*r-l))&1:
                    m |= 1<<s
                    break
        return u,m
    pumps = [0]+[sum(((D[9*b][s][s]>>(18*b))&1)<<s for s in range(3)) for b in range(1,Bc+1)]
    for c,d in marks:
        initial = [mask(7+9*a,c,d) for a in range(Bc)]
        u,m = initial[0]
        base[bool(u),bool(m)] += 1
        def period(i):
            for b in range(1,Bc+1):
                if all(pumps[b] & ((z[0]|z[1]) if i==2 else z[i]) for z in initial[:b]):
                    return b
            return 0
        b = period(2)
        stats[b]+=1
        marginals[bool(period(0)),bool(period(1))]+=1
        if not b:
            bad.append((w,(c,d),[(7+9*a,bool(x|y)) for a,(x,y) in enumerate(initial) if not(x|y)]))
print("scalar templates x marks:",sum(stats.values()),"r=7 (unmarked,marked):",dict(base))
print("all-rank pump certificate, minimal tested period in progression index, 0=unresolved:",dict(stats))
print("individual branches certified for whole progression:",dict(marginals))
print("unresolved:",len(bad),bad[:12])
```
