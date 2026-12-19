```python
from itertools import combinations, product
from collections import Counter
import numpy as np

E = np.eye(5, dtype=int)
u = E[3] + E[4]
H = np.array([0*u, *E, *(u-E[i] for i in range(3))])
T = np.array([*H, u])
cap = [7]*9 + [6]
zero = (0,)*5

# Both surviving templates, in both loss rows, aggregate to this same box.
R = np.zeros((41,) + (8,)*5, dtype=bool)
R[(0,) + zero] = True
for h, m in zip(T, cap):
    old = R.copy()
    for d in range(1, m+1):
        R[d:] |= np.roll(old[:-d], tuple(d*h), axis=(1,2,3,4,5))
print("Homogeneous packet targets 8,40:", [int(R[(j,)+zero]) for j in (8,40)])
holes = np.argwhere(~R[39])
print("Full list of missing sums at length 39:", holes.tolist())
assert np.array_equal(holes, np.array([(-u) % 8]))

# Independent six-distinct-parity-fiber test. For each binary kernel plane,
# compute fiber occupancies, then test lifts of its three independent dual rows.
V = np.array(list(product(range(8),repeat=5)), dtype=int)
par = (V % 2) @ (1 << np.arange(5))
planes = sorted({tuple(sorted((i,j,i^j))) for i,j in combinations(range(1,32),2)})
for m in (0,6):
    X = np.array([*H,u,u,H[m]])
    p = (X%2) @ (1 << np.arange(5))
    binary = lifted = 0
    for K in planes:
        fibers = {}
        for i,v in enumerate(p):
            k = min([int(v)]+[int(v)^x for x in K])
            fibers.setdefault(k,[]).append(i)
        if sorted(map(len,fibers.values())) != [2]*6:
            continue
        binary += 1
        D = np.array([X[i]-X[j] for i,j in fibers.values()])
        allowed = set(par[np.all(((V@D.T)%8)==0,axis=1)])
        lifted += len(allowed)==8
    print("medium ID",m,"six-pair parity kernels / liftable kernels:",binary,lifted)
    diffs = np.array(list(product((0,4),repeat=5)))
    required = (-H[m]-diffs)%8
    success = R[39][tuple(required.T)]
    print("four-plus-four mixed packet gives a 40-sum:",int(success.sum()),"/",len(success))
    assert success.all()

# Recover an original indexed 320-subsequence on the explicit m=0 lift.
# In the length-39 packet box solve the five coordinate equations for the
# five basis counts; the zero count is then forced by length.
v = E[0]-E[1]
wanted = (-4*v)%8
ws = []
for y in product(range(8),repeat=3):
    for b in range(7):
        x = tuple((wanted[:3]+y)%8)
        r,s = (wanted[3:]-b-sum(y))%8
        z = 39-sum(x)-r-s-sum(y)-b
        if 0<=z<=7:
            w = tuple(map(int,(z,*x,r,s,*y,b)))
            assert np.array_equal((np.array(w)@T)%8,wanted)
            ws.append(w)
# Old zero packets split 4+3 between formal types 0 and 11; old u packets
# split 3+3 between types 9 and 10. Add four leftover terms of 0 and 11.
w = min(ws, key=lambda a:(sum(i>0 for i in a),a))
z,*middle,b = w
a0,a9 = min(z,4),min(b,3)
counts = np.array([8*a0+4, *(8*i for i in middle), 8*a9, 8*(b-a9), 8*(z-a0)+4])
lift = np.array([*H,u,u+8*v,8*v])
M = np.array([38]+[63]*8+[31]*3)
assert counts.sum()==320 and np.all(counts<=M) and not np.any((counts@lift)%64)
print("Explicit lift: 39-packet count vectors for mixed-packet completion:",len(ws))
print("A 320-term selection:",counts.tolist(),"integer coordinate sum:",(counts@lift).tolist())
```
