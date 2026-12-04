```python
# Bound the entire matching bucket behind the L=2 example, not just
# block-symmetric tables. Fold at the pivot. Suppose the only allowed
# quintic is on the five common coordinates; let all other bits be private.
# For each private input, retain the six integer negative-output counts on
# common Hamming layers. Level 5 and the level-4 sum are fixed across slices;
# level r<=3 has private degree <=4-r. Optimize the two glue arms separately.
import itertools, math, time
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

start=time.monotonic()
C=math.comb
M=np.array([C(5,i) for i in range(6)],dtype=np.int64)
def K(r,i):
    return sum((-1)**j*C(i,j)*C(5-i,r-j) for j in range(r+1)
               if j<=i and r-j<=5-i)
Kmat=np.array([[K(r,i) for r in range(6)] for i in range(6)],dtype=np.int64)
pool=defaultdict(list)
for h in itertools.product(*(range(int(v)+1) for v in M)):
    s=(M-2*np.asarray(h))@Kmat    # 32 times each common level sum
    pool[int(s[5])//2,int(s[4])].append(s[:4])
pool={k:np.array(v,dtype=np.int64) for k,v in pool.items()}
def witness_top(code):
    return sum((-1)**(a+b)*C(3,a)*C(2,b)*
               (1-2*((code>>((a*3+b)*3))&1))
               for a in range(4) for b in range(3))//2
wit=witness_top(0x9fc020100)
assert wit==witness_top(0xfeed36805)
print("11-bit witness has 16*quintic =",wit,"; slice signatures",len(pool),flush=True)

# Exact rounding: for g=1-2 sum_B b_B prod_{i in B}(1-x_i)/2,
# 16(L(g)+w E g)=16w+sum_B (|B|-w)*2^(5-|B|)*b_B.
# For w even, only degree 5 survives mod 4, with b_[5]=16*quintic.
def rounded(U16,a,w):
    return U16-(U16-(5-w)*a)%4

@lru_cache(None)
def fd(k,m):
    return sparse.diags([(-1)**j*C(m,j) for j in range(m+1)],
                        range(m+1),shape=(k+1-m,k+1),dtype=np.int64,format='csr')
def matrices(k,P):
    n=len(P)
    parts=[sparse.kron(fd(k,5-r),P[:,r].reshape(1,-1),format='csr')
           for r in range(4) if k>=5-r]
    B=sparse.vstack(parts,format='csr') if parts else sparse.csr_matrix((0,(k+1)*n),dtype=np.int64)
    S=sparse.kron(sparse.eye(k+1,dtype=np.int64),np.ones((1,n),dtype=np.int64),format='csr')
    return B,sparse.vstack((S,B),format='csr'),np.r_[np.ones(k+1),np.zeros(B.shape[0])]
def cost(k,w,P):
    return np.array([C(k,j)*(P[:,1]+(k-2*j+w)*P[:,0]) for j in range(k+1)],
                    dtype=np.int64)
def cap(k,a,w,deadline):
    groups=[]
    for (b,q),P in pool.items():
        if b!=a: continue
        c=cost(k,w,P)
        trivial=rounded(int(c.max(axis=1).sum())//(2*(1<<k)),a,w)
        groups.append((trivial,q))
    best=-10000; calls=0
    for trivial,q in sorted(groups,reverse=True):
        if trivial<=best: break
        if time.monotonic()>deadline: return None
        P=pool[a,q]; c=cost(k,w,P)
        B,A,rhs=matrices(k,P)
        ub=trivial
        if B.shape[0]:
            res=linprog(-c.ravel().astype(float)/(1<<k),A_eq=A,b_eq=rhs,
                        bounds=(0,None),method='highs',
                        options={'time_limit':min(5.,max(.1,deadline-time.monotonic()))})
            calls+=1
            if res.success:
                # Any multipliers give a rigorous weak-duality bound: B alpha=0
                # and each private layer has nonnegative masses summing to one.
                D=1<<max(k,25)
                p=np.rint(res.eqlin.marginals[k+1:]*D)
                if np.all(np.isfinite(p)) and np.max(np.abs(p),initial=0)<2**49:
                    p=p.astype(np.int64)
                    maxcol=int(np.asarray(abs(B).sum(axis=0)).max())
                    if int(np.max(np.abs(p),initial=0))*maxcol<2**60:
                        adj=c*(D//(1<<k))+(B.T@p).reshape(c.shape)
                        exact=sum(map(int,adj.max(axis=1)))//(2*D)
                        ub=min(ub,rounded(exact,a,w))
        best=max(best,ub)
    return best,calls

results={}
# Testing k private bits per arm also bounds smaller arms, by dummy padding.
for k,all_tops in [(3,True),(5,True),(8,True),(12,False),(31,False),(12,True),(16,True)]:
    bounds={}; nc=0
    order=sorted({a for a,q in pool},key=lambda a:(abs(a-wit),a)) if all_tops else [wit]
    for a in order:
        if (k,a) not in results:
            arms=[cap(k,a,w,start+260) for w in [0,2]]
            if any(v is None for v in arms): break
            results[k,a]=[v[0] for v in arms]; nc+=sum(v[1] for v in arms)
        l,h=results[k,a]; bounds[a]=Q(l+h,32)
        if a==wit:
            print("witness bucket",k,"arm caps",Q(l,16),Q(h,16),"child cap",bounds[a],flush=True)
    if bounds:
        print("k",k,"signatures covered",len(bounds),"/",len(order),
              "largest certified cap",max(bounds.values()),"passing or inconclusive",
              [(a,str(u)) for a,u in bounds.items() if u*u>5],
              "LPs",nc,flush=True)
    if time.monotonic()>start+260: break
```
