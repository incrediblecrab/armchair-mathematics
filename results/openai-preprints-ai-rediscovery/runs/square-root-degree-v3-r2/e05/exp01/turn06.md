```python
from math import comb
from itertools import product
import numpy as np
from scipy.optimize import linprog

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

# Minimal peripheral arity among *mixed* score>=53 families.
# Equal folding of a pair changes its integer score, for b=0,1,2:
# -- : 2-b, ++ : 4-b, +- : -(3-b). A surviving width-6
# pattern can be split back to width 7; drop nonpositive leaves.
# Thus every fold loses at least g=score-52, even after normalizing.
def ranges():
    ans=[]
    for z in range(2):
        for v in range(14):
            for e in range(67):
                S=3*z+2*v+e
                if S<53: continue
                g=S-52
                for n in range(8,41):
                    if C(n,2)*g>8*e-3*v-42*z:continue
                    if any(sum(h*C(n-7,j-b) for b,h in enumerate((z,v,e)))>C(n,j)
                           for j in range(n+1)):continue
                    ans.append((n,z,v,e))
    return ans

def root(n,Z,V,E):
    g=3*Z+2*V+E-52
    types=[]
    # d=e-pair degree; in the star tournament at most 5 negatives per edge
    for d in range(12):
        l=n-1-d
        T=[(b,r,p,q) for b,M in enumerate((Z,V,E)) if M
           for r in (-1,0,1) if b>=(r==1)
           for p in range(b-(r==1)+1) for q in range(8-b-(r==-1))
           if (r!=1 or b!=2 or p==1) and p+q<=d and
           7-(r!=0)-p-q<=l]
        def prob(a,j,p,q):
            return C(a-p-q,j-p)/C(a,j)
        ub=[]; rhs=[]
        for a in (-1,1):
            for j in range(d+1):
                for k in range(l+1):
                    ub.append([(r!=-a)*prob(d,j,p,q)*
                               prob(l,k,b-(r==1)-p,7-b-(r==-1)-q)
                               for b,r,p,q in T])
                    rhs.append(1)
        def bound(row,val):ub.append(row);rhs.append(val)
        bound([-q*(b==2 and r==1) for b,r,p,q in T],-C(d,2))
        # Equal-fold losses summed over neighbors, and over nonneighbors
        # of root separately; a pair-edge adds 2 to its fold gain.
        for near,num in ((True,d),(False,l)):
            def gain(b,r,p,q):
                P=p if near else b-(r==1)-p
                Q=q if near else 7-b-(r==-1)-q
                return (P*(4-b)-Q*(3-b) if r==1 else
                        Q*(2-b)-P*(3-b) if r==-1 else 0)
            bound([gain(*t) for t in T],-num*g)
        # Root fixed to - or +: a matching literal is deleted, every opposite dies.
        for a in (-1,1):
            bound([(0 if r==0 else -(3-b) if r!=a else (4-b if r==1 else 2-b))
                   for b,r,p,q in T],-g)
        eq=[[int(b==i) for b,r,p,q in T] for i,M in enumerate((Z,V,E)) if M]
        vals=[M for M in (Z,V,E) if M]
        eq.append([int(b==2 and r==1) for b,r,p,q in T]);vals.append(d)
        # At most one pattern with a given singleton positive.
        bound([int(b==1 and r==1) for b,r,p,q in T],1)
        # Work with a scaled local polytope, with a variable for how many
        # vertices of degree d occur. Glue all these polytopes below.
        types.append((T,np.array(ub),rhs,np.array(eq),vals))
    from scipy.sparse import block_diag,csr_matrix,vstack
    A=block_diag([np.column_stack((ub,-np.array(rhs))) for T,ub,rhs,eq,vals in types],format='csr')
    F=block_diag([np.column_stack((eq,-np.array(vals))) for T,ub,rhs,eq,vals in types],format='csr')
    def glob(fn):
        return [v for d,(T,*_) in enumerate(types) for v in [*(fn(d,*t) for t in T),fn(d,0,9,0,0)]]
    rows=[glob(lambda d,b,r,p,q:int(r==9))];tot=[n]
    for i,M in enumerate((Z,V,E)):
        if not M:continue
        for a,h in ((1,i),(-1,7-i)):
            rows.append(glob(lambda d,b,r,p,q:int(b==i and r==a)));tot.append(M*h)
    F=vstack([F,csr_matrix(rows)])
    # d_total(root) = d + singletonPositive(root). Bound the latter's
    # conflict contribution separately by V*(M-1).
    M=Z+V+E
    obj=glob(lambda d,b,r,p,q:-d*int(r==-1))
    res=linprog(obj,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=F,
                b_eq=[*np.zeros(F.shape[0]-len(tot)),*tot],bounds=(0,None),method='highs')
    return None if not res.success else round(-res.fun+V*(M-1)-C(M,2),3)

R=ranges()
print("after layer/merge arithmetic:",len(R),R,flush=True)
for t in R:
    a=root(*t)
    if a is not None and a>=-1e-6: print("survives",t,"pair slack",a,flush=True)
```\
