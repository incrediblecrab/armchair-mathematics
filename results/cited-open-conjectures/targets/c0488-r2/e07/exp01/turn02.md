```python
from itertools import product, combinations
import numpy as np

def parents(v):
    return [v[:i] + (x-1,) + v[i+1:] for i,x in enumerate(v) if x]

def box_layers(n):
    box = list(product(range(3), repeat=n))
    P = [[v for v in box if sum(v)==t] for t in range(2*n+1)]
    caps = []
    for A,B in zip(P,P[1:]):
        idx = {v:i for i,v in enumerate(A)}
        masks = [sum(1<<idx[w] for w in parents(v)) for v in B]
        N = 1<<len(A)
        counts = np.zeros(N,dtype=np.int16)
        for m in masks:
            counts[m] += 1
        for i in range(len(A)):
            z = counts.reshape(-1,2,1<<i)
            z[:,1,:] += z[:,0,:]
        card = np.fromiter((s.bit_count() for s in range(N)),dtype=np.int8,count=N)
        cap = np.full(len(A)+1,-1,dtype=np.int16)
        np.maximum.at(cap,card,counts)
        for a,b in enumerate(cap):
            s = (1<<a)-1
            allowed = [v for v,m in zip(B,masks) if (s&m)==m]
            assert allowed == B[:int(b)]
        caps.append(list(map(int,cap)))
    return P,caps

T,g = box_layers(3)
F,G = box_layers(4)
print("Exact growth caps from ALL four-variable degree subsets:")
for t,row in enumerate(G):
    print(t,row)
print("Subsets checked in 3 and 4 variables:",
      sum(2**len(p) for p in T[:-1]),sum(2**len(p) for p in F[:-1]))

def width(j):
    return len(T[j]) if 0<=j<=6 else 0
def cap(j,a):
    if j==-1: return 1
    if 0<=j<6: return g[j][a]
    return 0
for t,row in enumerate(G):
    E = [-1]*len(row)
    for a in product(*(range(1+width(t-i)) for i in range(3))):
        b = [cap(t-i,a[i]) for i in range(3)]
        E[sum(a)] = max(E[sum(a)],b[0]+min(b[1],a[0])+min(b[2],a[1]))
    assert E == row
print("All split-filtration inequalities suffice, with lex prolongations verified to be prefixes.")

for budget,quadratic in ((24,10),(12,None),(13,None)):
    best = (-1,())
    for a in range(5):
        for b in range(G[1][a]+1):
            if quadratic is not None and b!=quadratic: continue
            for c in range(G[2][b]+1):
                h = [1,a,b,c]
                if sum(h)>budget: continue
                for t in range(3,8):
                    h.append(G[t][h[-1]])
                best = max(best,(sum(h),tuple(h)))
    print("Cubic budget, required h2, max box length, attaining profile:",budget,quadratic,*best)

grid = list(product(range(3),repeat=4))
powers = [a for a in product(range(4),repeat=4) if sum(a)<=3]
for n in (37,39):
    D = set(grid[:n])
    generators = [a for a in grid if a not in D and all(w in D for w in parents(a))]
    kernel = [a for a in powers if a not in D]
    base = [v for v in grid if not any(all(x<=y for x,y in zip(a,v)) for a in kernel)]
    assert base == grid[:n] and max(map(sum,generators))<=3
    assert all(tuple(3*int(i==j) for i in range(4)) in kernel for j in range(4))
    print("Newton grid witness: length, cubic kernel dimension, minimal missing box exponents:",
          n,len(kernel),generators)
```
