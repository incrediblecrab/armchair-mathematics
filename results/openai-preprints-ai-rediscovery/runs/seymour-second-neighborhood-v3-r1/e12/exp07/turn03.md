```python
import numpy as np
from collections import Counter
from scipy.optimize import linprog

# Attach an exterior directed cycle whose successive vertices have single
# heads 0,...,0,1,...,1,2,...,2 (L of each). No reservoir arc enters the
# cycle. Its uniform dual has exactly zero restored cost at each triangle
# vertex. In EVERY local dual its vertex masses must be equal, since the
# cycle-column inequalities are y[i-1] <= y[i-2]. Eliminate them exactly.
L = 12
rng = np.random.default_rng(90743)
def mat(A):
    return A - ((A @ A > 0) & (A == 0)).astype(int)

def local(A, M, T):
    D = T + list(range(3,len(A)))
    N = mat(A[np.ix_(D,D)])
    # Last variable = total cycle mass. The cycle sees a retained triangle
    # head directly L times; the predecessor block reaches it L times if
    # that predecessor is retained, and once across a cycle boundary otherwise.
    row = []
    for j in D:
        if j < 3:
            row.append(0 if (j-1)%3 in T else L-1)
        else:
            row.append(-L*sum(A[h,j] for h in T))
    cost = np.r_[M[D,:3].sum(axis=1),0]
    N = np.vstack([N,np.array(row)/(3*L)])
    g = linprog(cost,A_ub=N.T,b_ub=np.zeros(len(D)),A_eq=np.ones((1,len(cost))),
                b_eq=[1],method='highs')
    assert g.success,g.message
    return g.fun

def draw(k):
    # Threefold symmetry. Suppress every external two-step k -> t -> k-1:
    # if present, k itself can pay the exposed source column of a retained arc.
    n=3+3*k
    A=np.zeros((n,n),dtype=int)
    A[[0,1,2],[1,2,0]]=1
    def orb(i): return [3*i+b for b in range(3)]
    def arc(i,j,d):
        for b in range(3): A[orb(i)[b],orb(j)[(b+d)%3]]=1
    types=[]
    for i in range(1,k+1):
        # type entries: +1 means exterior -> H, -1 means H -> exterior
        if i==1 or (i>2 and rng.random()<.45):
            t=[-1, int(rng.random()<.75),0]
            if t[1]==0 and rng.random()<.5: t[2]=-1
        else:
            t=(rng.random(3)<rng.uniform(.4,1.)).astype(int).tolist()
        types.append(t)
        for d,z in enumerate(t):
            if z==1: arc(i,0,d)
            if z==-1: arc(0,i,(-d)%3)
    p=rng.uniform(.09,.76)
    for i in range(1,k+1):
        if rng.random()<p: arc(i,i,int(rng.integers(1,3)))
        for j in range(i+1,k+1):
            for d in range(3):
                if rng.random()<p:
                    if rng.random()<.5: arc(i,j,d)
                    else: arc(j,i,(-d)%3)
    return A

def run():
    for k in range(2,8):
        cnt=Counter()
        best=-100.
        for _ in range(15000):
            A=draw(k)
            M=mat(A)
            if M[3:,:3].sum(axis=1).max()<=0: continue
            cnt['screened']+=1
            a=local(A,M,[0])
            if a<1.e-8: continue
            cnt['singleton strictly separated']+=1
            b=local(A,M,[0,1])
            best=max(best,b)
            if b>1.e-8:
                print('GAIN: k,L',k,L,'minima',a,b,flush=True)
                print('reservoir arcs',[(int(i),int(j)) for i,j in zip(*A.nonzero())])
                return
        print(k,dict(cnt),'best pair minimum conditional on strict singleton',best,flush=True)
run()
```
