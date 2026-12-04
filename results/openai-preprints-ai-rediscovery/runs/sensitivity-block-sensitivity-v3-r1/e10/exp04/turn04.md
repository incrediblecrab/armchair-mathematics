```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Try to certify all cycle profiles at once, without specifying their lengths.
# Orient each odd cycle, make every independent pair a 2-cycle. Thus the
# 33-2a neutral vertices carry a derangement sigma, and every {i,sigma(i)}
# is pinned true. For a uniform k-subset record only the number of sensitive
# singletons, and the multisets of directed path and cycle lengths induced
# on the neutral part. The LP does not assume the coloring has any symmetry.
@lru_cache(None)
def parts(n,m):
    if n==0: return ((),)
    return tuple((i,)+p for i in range(m,n+1) for p in parts(n-i,i))

def types(k,a):
    return [(s,P,C) for s in range(min(k,a)+1) for h in range(k-s+1)
            for P in parts(h,1) for C in parts(k-s-h,2)]

# Deletion classes at H: multiplicity of the class, resulting type G,
# new vertex is special?, and lengths of the paths of G whose terminal
# successor or initial predecessor, respectively, is this new vertex.
def deletions(H):
    s,P,C=H
    if s: yield s,(s-1,P,C),True,0,0
    for l,m in Counter(P).items():
        base=list(P);base.remove(l)
        for j in range(l):
            h=l-1-j
            A=tuple(sorted(base+[z for z in (j,h) if z]))
            yield m,(s,A,C),False,j,h
    for l,m in Counter(C).items():
        base=list(C);base.remove(l)
        yield l*m,(s,tuple(sorted(P+(l-1,))),tuple(base)),False,l-1,l-1

def flaglp(a,R,oddmin,limit):
    N=33-a
    shapes=[types(k,a) for k in range(R+1)]
    bounds=[]
    def var(lo=0,hi=1):
        bounds.append((lo,hi))
        return len(bounds)-1
    mass={}
    for k,Hs in enumerate(shapes):
        for H in Hs:
            s,P,C=H
            pin=None
            if k==0 or (k==1 and not s): pin=0
            elif k==1 or (k==2 and (P==(2,) or C==(2,))): pin=1
            for c in (0,1):
                mass[H,c]=var(0,0 if pin is not None and c!=pin else 1)
    eq={};ub={}
    def plus(mat,r,j,v):
        if not v:return
        if r not in mat: mat[r]=Counter()
        mat[r][j]+=v
    be=Counter();bu=Counter()
    for H in shapes[0]:
        be['one']=1;plus(eq,'one',mass[H,0],1)
    # Discount the spurious all-2-cycle pseudo-profile, optionally, by using
    # a lower bound oddmin on the number of vertices in cycles of length >=3.
    if oddmin:
        for c in (0,1):
            plus(ub,'two',mass[(0,(),(2,)),c],2*comb(N,2))
        bu['two']=N-a-oddmin
    for k,Hs in enumerate(shapes):
        for H in Hs:
            s,P,C=H
            for c in (0,1):
                # Full budget in units (k+1) * Pr(uniform k-subset).
                plus(ub,('budget',H,c),mass[H,c],-4*(k+1))
                if k==R:continue
                plus(eq,('total',H,c),mass[H,c],-(k+1))
                plus(eq,('special',H,c),mass[H,c],-(k+1)*(a-s))
                for l,m in Counter(P).items():
                    for side in ('succ','pred'):
                        plus(eq,(side,H,l,c),mass[H,c],-(k+1)*m)
        if k==0:continue
        for H in Hs:
            for t,(deg,G,spec,left,right) in enumerate(deletions(H)):
                for c in (0,1):
                    plus(eq,('split',H,t,c),mass[H,c],-1)
                    for d in (0,1):
                        # x = probability of H with color c and, after
                        # deleting a uniform vertex of this class, color d.
                        x=var()
                        plus(eq,('split',H,t,c),x,1)
                        plus(eq,('total',G,d),x,deg)
                        # binom(N,k)/binom(N,k-1)=(N-k+1)/k.
                        if spec:plus(eq,('special',G,d),x,(N-k+1)*deg)
                        if left:plus(eq,('succ',G,left,d),x,(N-k+1)*deg)
                        if right:plus(eq,('pred',G,right,d),x,(N-k+1)*deg)
                        if c!=d:
                            plus(ub,('budget',H,c),x,(k+1)*deg)
                            plus(ub,('budget',G,d),x,(N-k+1)*deg)
    slack=var(0,None)
    for r in ub:
        if r[0]=='budget':
            _,(s,P,C),_=r
            ub[r][slack]=-(1+s+sum(P)+sum(C))
    def matrix(rows,b):
        rr=[];cc=[];vv=[];rhs=[]
        for i,(r,vec) in enumerate(rows.items()):
            for j,v in vec.items():
                if v:rr.append(i);cc.append(j);vv.append(v)
            rhs.append(b[r])
        return (coo_matrix((np.array(vv,dtype=np.int64),(rr,cc)),
                           shape=(len(rows),len(bounds))).tocsr(),rhs)
    E,er=matrix(eq,be);U,ur=matrix(ub,bu)
    cost=np.zeros(len(bounds));cost[-1]=1
    sol=linprog(cost,A_ub=U,b_ub=ur,A_eq=E,b_eq=er,bounds=bounds,
                method='highs',options={'time_limit':limit})
    if sol.status!=0:return ('status',sol.status,len(bounds))
    if sol.fun<1e-8:return ('zero numerical slack',len(bounds))
    # Integer Farkas check: lambda>=0 for <= rows, unrestricted for equalities.
    for scale in (10**5,10**8,10**11,10**14):
        lu=[max(0,round(-float(z)*scale)) for z in sol.ineqlin.marginals]
        le=[round(-float(z)*scale) for z in sol.eqlin.marginals]
        coeff=[0]*slack
        for mat,lam in [(ub,lu),(eq,le)]:
            for row,w in zip(mat.values(),lam):
                if w:
                    for j,v in row.items():
                        if j!=slack:coeff[j]+=v*w
        low=sum(v*(lo if v>=0 else hi) for v,(lo,hi) in zip(coeff,bounds))
        high=sum(v*w for v,w in zip(ur,lu))+sum(v*w for v,w in zip(er,le))
        if low>high:
            return ('CERT',len(bounds),scale,low,high,sum(w!=0 for w in lu+le))
    return ('uncertified',sol.fun,len(bounds))

start=monotonic()
pending=list(range(5))
for R in (4,5,6,7,8):
    nxt=[]
    for a in pending:
        if monotonic()-start>262:break
        out=flaglp(a,R,0,12)
        print('a,R,no count prior',a,R,out,flush=True)
        if out[0]!='CERT':
            out=flaglp(a,R,9,12)
            print('a,R,at least nine odd-cycle vertices',a,R,out,flush=True)
            if out[0]!='CERT':nxt.append(a)
    if monotonic()-start>262:break
    pending=nxt
    if not pending:break
```
