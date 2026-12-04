```python
import itertools, math
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Target a whole open patch of genuinely oblique pairs, not just rational
# directions. Use four simultaneous oblique budgets so both components of
# either velocity can subsequently vary independently.
vs = [(3,1,2),(3,-4,1),(3,1,1),(3,-4,2)]
def Q(d,A,B):
    return d*d+A*A+B*B+d*(A-B)
assert all(Q(*v)==11 for v in vs)

def packing(n,I,J,H=10**7):
    points=[]; blocks=[]; short=[]; long=[]
    ns=nl=0
    for t in range(n):
        X,Y=n-t-J,t+I
        if min(X,Y)<=0: continue
        blocks.append((len(points),X,Y))
        for y in range(Y):
            for x in range(X):
                points.append((t,x,y))
                s,l=(y,x) if Y<=X else (x,y)
                short.append(ns+s); long.append(nl+l)
        ns+=min(X,Y); nl+=max(X,Y)
    N=len(points)
    assert 4*ns==n*n+2*n*(I-J)
    eq=coo_matrix((np.ones(N),(short,range(N))),shape=(ns,N+1)).tocsr()
    rr=list(long); cc=list(range(N)); data=[1]*N
    groups=[]; off=nl
    for d,A,B in vs:
        group={}; labels=[]
        for t,x,y in points:
            key=(d*x-A*t,d*y-B*t)
            labels.append(group.setdefault(key,len(group)))
        groups.append(labels)
        rr.extend(off+j for j in labels); cc.extend(range(N)); data.extend([1]*N)
        rr.extend(range(off,off+len(group))); cc.extend([N]*len(group)); data.extend([-1]*len(group))
        off+=len(group)
    ub=coo_matrix((data,(rr,cc)),shape=(off,N+1)).tocsr()
    res=linprog(np.r_[np.zeros(N),1],A_eq=eq,b_eq=np.ones(ns),A_ub=ub,
                b_ub=np.r_[np.ones(nl),np.zeros(off-nl)],method="highs",
                options={"time_limit":12})
    if not res.success: return None
    f=np.floor((H-8)*np.maximum(0,res.x[:N])).astype(np.int64)
    for start,X,Y in blocks:
        W=f[start:start+X*Y].reshape(Y,X)
        if Y>X: W=W.T
        cap=H-W.sum(axis=0)
        assert cap.min()>=0
        j=0
        for row in W:
            need=H-int(row.sum())
            assert need>=0
            while need:
                while cap[j]==0: j+=1
                add=min(int(cap[j]),need)
                row[j]+=add; cap[j]-=add; need-=add
        assert np.all(W.sum(axis=1)==H) and np.all(W.sum(axis=0)<=H)
    loads=[]
    for labels in groups:
        z=np.zeros(max(labels)+1,dtype=np.int64)
        np.add.at(z,labels,f)
        loads.append(int(z.max()))
    return loads,int(f.max())

# The offset-averaged measure has ordinary raw density n*f/H on its
# polyhedral cells and zero outside T. Its discontinuities are on planes
# n*t,n*x,n*y,n*(x+t),n*(y-t) integral. Along a reference line with
# slopes (a,b), the last four plane functions have speeds a,b,a+1,b-1.
# If both slopes move by <=eta, intercepts at t=0 kept fixed, the line
# can see different densities only within eta of one of those planes.
# On [0,1], for nonzero speed s, this takes time at most
# 2*eta*(n*abs(s)+3)/abs(s), provided 2*n*eta<=1.
# The reference t-integral bound is d*maxload/H, not maxload/H:
# a primitive lattice vector steps by d/n in the t coordinate.
H=10**7
for n in [8,10,12,16,20,24,28]:
    pack=[packing(n,I,J,H) for I,J in itertools.product(range(2),repeat=2)]
    if None in pack:
        print("LP time limit",n,flush=True)
        continue
    worst=max(max(loads) for loads,_ in pack)
    print("n",n,"loads / H",[loads for loads,_ in pack],flush=True)
    if 11*worst**2>=H**2: continue
    density=F(n*max(top for _,top in pack),H)
    success=True
    for j,(d,A,B) in enumerate(vs):
        L=F(d*max(loads[j] for loads,_ in pack),H)
        a,b=F(A,d),F(B,d)
        lip=density*2*sum(n+3/abs(s) for s in [a,b,a+1,b-1])
        for k in range(1,16):
            eta=F(1,10**k)
            if 2*n*eta>1: continue
            # Regular physical speed squared, maximized at a box corner.
            speed2=max(F(1,2)+(a+F(1,2)+i*eta)**2+(b-F(1,2)+l*eta)**2
                       for i,l in itertools.product([-1,1],repeat=2))
            if speed2*(L+lip*eta)**2<1: break
        else:
            success=False
        print("raw center",a,b,"density <=",density,"integral <=",L,
              "+",lip,"*eta; certified eta",eta,flush=True)
    if success: break
```
