```python
from math import comb, prod
from itertools import product
import numpy as np
import networkx as nx

A = [(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)]
v = (-1,1,1,1,-2)
g = [sum(x << i for i,x in enumerate(a+c)) for a in A for c in A]
choose = lambda n,k: comb(n,k) if 0 <= k <= n else 0

# B=2*1_U+1_V, where V is any (33-2|U|)-subset of S.
# A 12-cell zero-XOR subset of U certifies X=8 on those cells,
# even if the loss is at a selected cell with B=2.
def lut(gs):
    xor = np.array([0], dtype=np.uint8)
    wt = np.array([0], dtype=np.uint8)
    for x in gs:
        xor = np.r_[xor, xor ^ x]
        wt = np.r_[wt, wt + 1]
    return xor,wt

lo,lw = lut(g[:15])
hi,hw = lut(g[15:])
ok = np.empty(1 << 25, dtype=np.bool_)
blocks = ok.reshape(len(hi),len(lo))
for i,(x,w) in enumerate(zip(hi,hw)):
    blocks[i] = ((lw + w) == 12) & (lo == x)
for j in range(25):
    a = ok.reshape(-1,2,1 << j)
    np.logical_or(a[:,0],a[:,1],out=a[:,1])
cnt = [0]*26
for i,w in enumerate(hw):
    n = np.bincount(lw[blocks[i]], minlength=16)
    for j in range(16):
        cnt[int(w)+j] += int(n[j])
covered = total = 0
for t in range(7,17):
    s = 33-2*t
    mult = choose(25-t,19-t)*choose(19,s)
    good = cnt[t]*mult
    all_t = choose(25,t)*mult
    covered += good
    total += all_t
    print("t, odd cells, good U, all U, covered (S,B):",
          t,s,cnt[t],choose(25,t),good)
assert total == choose(25,19)*sum(choose(19,t)*choose(19,33-2*t) for t in range(7,17))
print("one-profile coverage",covered,"of",total,"unresolved",total-covered)

# Exercise the exact tight-rectangle test in the opposite extreme t=7.
S = [i for i in range(25) if i//5 < 3 or i in (15,16,17,20)]
U = [0,1,2,5,6,10,20]
B = np.zeros(25,dtype=int)
B[S] = 1
B[U] += 2
H = (2*B + (B>0)).reshape(5,5)
M = (4*B+3*(B>0)).reshape(5,5)
d = (0,0)
M[d] -= 3
assert M.sum()==186 and B.sum()==33 and len(S)==19
J = np.array(list(product(range(2),repeat=5)),dtype=int)
def margins(cap):
    out=[]
    for t in range(8):
        choices=[range((t*a)%8,int(h)+1,8) for a,h in zip(v,cap)]
        out.extend(r for r in product(*choices) if sum(r)==48)
    return np.array(sorted(out,key=lambda r:sum(abs(85*n-48*int(h)) for n,h in zip(r,cap))),dtype=int)
Rs,Cs = margins(H.sum(1)),margins(H.sum(0))
CJ = Cs@J.T
HJ = H@J.T
live = H>0
success = []
example = None
for R in Rs:
    bound = np.minimum(R[:,None],HJ).sum(0)
    for idx in np.flatnonzero(np.all(CJ<=bound,axis=1)):
        C=Cs[idx]
        tight=CJ[idx]==bound
        # A loss at (i,j) spoils this pair exactly if some tight J contains
        # j and the i-th summand min(R_i,H(i,J)) drops under that loss.
        kill = ((HJ[:,tight]<=R[:,None]).astype(int) @ J[tight])>0
        if not (live & ~kill).any():
            continue
        if example is None and not kill[d]:
            example=(R.copy(),C.copy())
        live &= kill
        success.append((R.tolist(),C.tolist(),int(live.sum())))
        if not live.any(): break
    if not live.any(): break
assert not live.any() and example is not None
R,C=example
h=M//2
D=nx.DiGraph()
for i in range(5):
    D.add_edge(10,i,capacity=int(R[i]))
    D.add_edge(5+i,11,capacity=int(C[i]))
    for j in range(5):
        D.add_edge(i,5+j,capacity=int(h[i,j]))
value,f=nx.maximum_flow(D,10,11)
assert value==48
X=np.array([[2*f[i][5+j] for j in range(5)] for i in range(5)])
sums=np.r_[X.sum(1)@np.array(A),X.sum(0)@np.array(A)]
assert X.sum()==96 and np.all(X<=M) and not (sums%16).any()
print("tight-cut certificates (R,C,loss locations remaining)",success)
print("M",M.tolist(),"X",X.tolist(),"coordinate sums",sums.tolist(),
      "indexed contribution",prod(comb(int(m),int(x)) for m,x in zip(M.flat,X.flat)))
```
