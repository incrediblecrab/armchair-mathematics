```python
from itertools import product
from math import comb, prod
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix

# Enlarge around the neutral swap in Turn 1: the two triples are its
# +++ and --- pins, r is the old decider, t the new decider. Activate
# three more padding bits. Keep symmetry within each of the three triples.
# First obtain an upper bound and target tables before lifting to trades:
# optimize directly on Boolean orbit values, not relaxed Fourier profiles.
g = (3,3,1,1,3)
K = list(product(*(range(a+1) for a in g)))
anti = lambda k: tuple(a-b for a,b in zip(g,k))
R = [k for k in K if k < anti(k)]
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def row(j,k):
    return prod(sum((-1)**i*C(b,i)*C(a-b,h-i) for i in range(h+1))
                for a,b,h in zip(g,j,k))
mult = np.array([prod(comb(a,b) for a,b in zip(g,k)) for k in R])
z = np.array([11-2*sum(k) for k in R])
f0 = np.array([1 if 7-2*sum(k[:3])>0 else -1 for k in R])
fneutral = f0.copy()
for i,k in enumerate(R):
    if (k[:2] in ((0,3),(3,0))) and k[2] != k[3]:
        fneutral[i] *= -1
# f = fneutral*(1-2*u), u binary. For a fixed frequency of block
# weights j, its transform on the full cube is 2*sum_{k in R} f(k)row(j,k).
Jhi = [j for j in K if sum(j) in (9,11)]
J7 = [j for j in K if sum(j)==7]
def W(J):
    return np.array([[row(j,k) for k in R] for j in J],dtype=int)
H = W(Jhi)
B = W(J7)
assert np.all(H@fneutral==0) and np.all(B@(fneutral-f0)%32==0)
weights = mult*z*fneutral
print('orbit pairs',len(R),'high rows',len(H),'degree-7 rows',len(B),flush=True)
# First take the entire first neutral move as our origin. Then search
# the whole Boolean table neighborhood, limiting the upper search by
# the conguence necessary for an integer sum of septic H_T:
# 64*Delta fhat(j) is even. Here 64*Delta fhat = -B@(fneutral*u)/8.
hmat = H*fneutral
bmat = B*fneutral
n,m = len(R),len(B)
def run(trade_parity, seconds):
    A = hmat
    c = weights
    lo = np.zeros(n)
    hi = np.ones(n)
    if trade_parity:
        A = np.block([[hmat,np.zeros((len(H),m))],
                      [bmat,-16*np.eye(m)]])
        c = np.r_[weights,np.zeros(m)]
        v = (abs(bmat).sum(axis=1)//16)
        lo,hi = np.r_[lo,-v],np.r_[hi,v]
    res = milp(c, integrality=np.ones(len(c)),bounds=Bounds(lo,hi),
               constraints=LinearConstraint(csr_matrix(A),0,0),
               options={'time_limit':seconds,'mip_rel_gap':0})
    print('parity',trade_parity,'status',res.message,
          'upper64L',(weights.sum()-2*res.mip_dual_bound)/16,flush=True)
    if res.x is None:
        return
    u = np.rint(res.x[:n]).astype(int)
    f = fneutral*(1-2*u)
    assert np.all(H@f==0)
    if trade_parity:
        assert np.all(B@(f-f0)%32==0)
    print('64L',int((mult*z)@f),'/16',
          'negative-mask',hex(sum(1<<i for i in range(n) if f[i]<0)),
          'changed orbit pairs',sum(u),flush=True)
print('neutral 64L',weights.sum()//16,flush=True)
run(False,45)
run(True,100)
```
