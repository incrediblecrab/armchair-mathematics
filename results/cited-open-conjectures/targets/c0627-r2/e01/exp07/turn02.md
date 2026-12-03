```python
from itertools import product, permutations
from collections import Counter
import numpy as np

arcs = [(7,i) for i in range(3)] + [(j,8) for j in range(3,7)]
arcs += [(i,j) for i in range(3) for j in range(3,7)]
U = np.array([[(m >> i) & 1 for i in range(9)] for m in range(512)], dtype=int)
D = np.array([U[:,u]*(1-U[:,v]) for u,v in arcs]).T.copy()
H = np.array([h for h in product(*map(range,(4,4,4,3,3,3,3)))
              if (7+sum(h))%3 == 0])
R = np.array([U[:,v]-U[:,u] for u,v in arcs[:7]]).T @ H.T
R += (U[:,7]-U[:,8])[:,None] * ((7+H.sum(1))//3)
valid = (R <= np.maximum(0,D.sum(1)-1)[:,None]).all(0)
R = R[:,valid]
active = R.max(1)>0
A = D[active]
B = R[active]
top = B.max(1)
def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
lookup = [[pack(row<=t) for t in range(int(mx)+1)] for row,mx in zip(B,top)]
allbits = (1<<B.shape[1])-1

# x_i=c_i/(q-1). In this box, L_i/K <= x_i <= V_i/K.
# y=7K/(q-1), so sum K*x_i=14K+y, and 0<y<=K for ALL q>=8.
# For each cut, min cut capacity/q at fixed y is
# 7*max(cutL,14K+y-outsideV)/(7K+y). Its minimum occurs at an
# endpoint or the crossing. All three evaluations below are integer exact.
K = 16
def classify(l,u,sl,su):
    ymin,ymax = max(0,sl-14*K), min(K,su-14*K)
    if ymax<=0 or ymin>ymax:
        return -1
    o = su-u
    mid = np.clip(l+o-14*K,ymin,ymax)
    def f(y):
        return 7*np.maximum(l,14*K+y-o)//(7*K+y)
    levels = np.minimum(np.minimum(f(ymin),f(ymax)),np.minimum(f(mid),top))
    bits = allbits
    for table,t in zip(lookup,levels.tolist()):
        bits &= table[t]
        if not bits:
            break
    return bits.bit_count()

P = [r+tuple(3+j for j in s)+tuple(7+4*i+j for i in r for j in s)
     for r in permutations(range(3)) for s in permutations(range(4))]
# Canonicalize half-boxes under the graph's row/column permutations.
seen = bytearray(1<<19)
sizes = A.sum(1)
summary = Counter()
failed = []
for m in range(1<<19):
    if seen[m]:
        continue
    idx = [j for j in range(19) if m>>j&1]
    orb = {sum(1<<p[j] for j in idx) for p in P}
    for t in orb:
        seen[t] = 1
    L = np.array([(K//2)*((m>>j)&1) for j in range(19)])
    V = L+K//2
    l = A@L
    u = l+(K//2)*sizes
    sl,su = map(int,(L.sum(),V.sum()))
    n = classify(l,u,sl,su)
    status = "impossible" if n<0 else "certified" if n else "open"
    summary[status,"orbits"] += 1
    summary[status,"labeled"] += len(orb)
    if not n:
        failed.append((m,len(orb),l,u,sl,su))
print("All-q half-box classification:",dict(summary),flush=True)
print("Open half-box orbits by number of high coordinates:",
      sorted(Counter(m.bit_count() for m,*_ in failed).items()),flush=True)

# For each open box, test every single-coordinate bisection. Record whether
# at least one such split certifies both children, one child, or neither.
quarter = Counter()
examples = {}
for m,w,l,u,sl,su in failed:
    best = -1
    for j in range(19):
        d = K//4
        a = d*A[:,j]
        left = classify(l,u-a,sl,su-d)
        right = classify(l+a,u,sl+d,su)
        k = int(left!=0)+int(right!=0)
        if k>best:
            best=k
        if k==2:
            break
    quarter[best,"orbits"] += 1
    quarter[best,"labeled"] += w
    examples.setdefault(best,m)
print("Number of children certified or impossible after best bisection:",dict(quarter))
print("Example open half-box masks by split score:",examples)
```
