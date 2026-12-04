```python
import itertools, numpy as np
from collections import Counter
from scipy.optimize import linprog

# Impose simultaneous threefold rotation. Averaging reduces separation on
# the restored triangle to the fixed price (1,1,1), and the six proper
# deletions to two LPs. Start with a cycle outside: uniform exterior dual.
def mat(A):
    return A - ((A@A>0)&(A==0)).astype(int)

def local(A, keep, c):
    m = mat(A[np.ix_(keep,keep)])
    s = linprog(c[keep], A_ub=m.T,b_ub=np.zeros(len(keep)),
                A_eq=np.ones((1,len(keep))), b_eq=[1],method='highs')
    assert s.status in (0,2)
    return (s.fun if s.success else float('inf')),s

def run():
    rng=np.random.default_rng(180023)
    for k in range(1,11):
        n=3+3*k
        ext=np.arange(3,n)
        D1=np.r_[0,ext]
        D2=np.r_[0,1,ext]
        base=np.zeros((n,n),dtype=int)
        base[[0,1,2],[1,2,0]]=1
        base[ext,np.roll(ext,-1)]=1
        cnt=Counter()
        best=(-100,None)
        for t in range(27**k if k<=3 else 75000):
            if k<=3:
                pat=np.reshape([(t//(3**i))%3 for i in range(3*k)],(k,3))
            else:
                p=rng.dirichlet([1.6,1.9,0.65])
                pat=rng.choice(3,(k,3),p=p)
            if not ((pat==1).any() and (pat==2).any()): continue
            # One orientation pattern for each rotation orbit of exterior vertices.
            tile=np.concatenate([np.roll(pat,b,axis=1) for b in range(3)])
            out=tile==1
            g=out[:,0].sum()-(np.roll(out[:,0],-1)&~out[:,0]).sum()
            if g<=0: continue    # exterior uniform dual already available with 0 restored
            A=base.copy()
            A[ext,:3]=out
            A[:3,ext]=(tile==2).T
            c=mat(A)[:,:3].sum(axis=1)
            if c[ext].sum()>0 or c.max()<=0: continue
            cnt['needs LP']+=1
            f,s1=local(A,D1,c)
            if f<0: continue
            cnt['one >=0']+=1
            b,s2=local(A,D2,c)
            score=min(f,b)
            if score>best[0]:
                best=(round(score,8),pat.tolist())
            if score>1e-8:
                print('GAIN',k,'pattern',pat.tolist(),'exterior costs',c[ext].tolist(),
                      'proper minima',f,b,'counts',dict(cnt),flush=True)
                return
        print('k',k,'counts',dict(cnt),'best',best,flush=True)
run()
```
