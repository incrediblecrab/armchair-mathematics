```python
import os, tempfile
work = tempfile.mkdtemp(prefix="cube_star_sq_")
src = r'''
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def hist(m,k):
    if k==0:
        yield (m,)
    else:
        for i in range(m+1):
            for t in hist(m-i,k-1):
                yield (i,)+t

def build(k,m):
    V={}; R=[]; C=[]; A=[]; rhs=[]
    def var(key):
        if key not in V: V[key]=len(V)
        return V[key]
    def row(terms,b=0):
        i=len(rhs); rhs.append(b)
        for j,v in terms:
            R.append(i); C.append(j); A.append(v)
    # A marked coordinate is (row identifier, row weight, bit value).
    def key(mark):
        if not mark: return ()
        if len(mark)==1: return (1,)+mark[0][1:]
        x,y=mark
        return (2,int(x[0]==y[0]))+tuple(sorted((x[1:],y[1:])))
    def markings(bits):
        for d in range(3):
            for t in combinations(bits,d): yield key(t)
    def mom(h,l,t): return var(('mu',h,l,t))
    H=list(hist(m,k))
    root=(m,)+(0,)*k
    target=(m-1,)+(0,)*(k-1)+(1,)
    for h in H:
        weights=[w for w,n in enumerate(h) for _ in range(n)]
        bits=[(i,w,b) for i,w in enumerate(weights) for b in [0]*(k-w)+[1]*w]
        den=Counter(markings(bits))
        # One decorated row for each row containing a crossing.
        opts=[(w,z,o) for w,n in enumerate(h) if n
              for z in range(k-w+1) for o in range(w+1) if z+o>0]
        def dec(start,remaining,ds,used):
            yield ds
            for i in range(start,len(opts)):
                w,z,o=opts[i]
                if z+o<=remaining and used[w]<h[w]:
                    used[w]+=1
                    yield from dec(i,remaining-z-o,ds+(opts[i],),used)
                    used[w]-=1
        labels=(0,) if h==root else (0,1)
        cols={(l,t):[] for l in (0,1) for t in den}
        for ds in dec(0,k,(),Counter()):
            marked=[(r,w,b) for r,(w,z,o) in enumerate(ds) for b in [0]*z+[1]*o]
            cnt=Counter(markings(marked))
            for l in labels:
                j=var(('star',h,l,ds))
                for t,v in cnt.items(): cols[l,t].append((j,v))
        for (l,t),terms in cols.items():
            row(terms+[(mom(h,l,t),-den[t])])
        row([(mom(h,l,()),1) for l in (0,1)],1)
    # Square oriented from its 00 corner. We allow distinct masses for
    # transposed square patterns; averaging restores the residual symmetry.
    def square(rest,a,b):
        same=(b is None)
        vs=[var(('sq',rest,a,b,p)) for p in range(16)]
        for q in range(4):
            i,j=q&1,q>>1
            h=list(rest)
            if same:
                w=a+i+j; h[w]+=1
                axes=((0,w,i),(0,w,j))
            else:
                u,v=a+i,b+j; h[u]+=1; h[v]+=1
                axes=((0,u,i),(1,v,j))
            h=tuple(h)
            for s in range(4):
                t=key(tuple(axes[e] for e in range(2) if s>>e&1))
                for l in range(2):
                    row([(v,1) for p,v in enumerate(vs) if (p>>q)&1==l
                         and all(((p>>(q^(1<<e)))&1)!=l for e in range(2) if s>>e&1)]
                        +[(mom(h,l,t),-1)])
    for rest in hist(m-1,k):
        for a in range(k-1): square(rest,a,None)
    if m>=2:
        for rest in hist(m-2,k):
            for a,b in combinations_with_replacement(range(k),2): square(rest,a,b)
    cost=np.zeros(len(V),dtype=np.int64); cost[mom(target,1,())]=-1
    mat=coo_matrix((np.array(A,dtype=np.int64),(R,C)),shape=(len(rhs),len(V))).tocsr()
    return V,mat,np.array(rhs,dtype=np.int64),cost

def run(k,m,limit):
    V,A,b,c=build(k,m)
    print('case',k,m,'variables',Counter(t[0] for t in V),'matrix',A.shape,A.nnz,flush=True)
    r=linprog(c,A_eq=A,b_eq=b,bounds=(0,1),method='highs',options={'time_limit':limit})
    print('status',r.message,flush=True)
    if not r.success: return
    print('optimum approx',-r.fun,'iterations',r.nit)
    fr=[Fraction(float(x)).limit_denominator(100000) for x in r.x]
    D=1
    for f in fr:
        D=lcm(D,f.denominator)
        if D>10**12: break
    if D<=10**12:
        x=np.rint(D*r.x).astype(np.int64)
        if np.all(x>=0) and np.all(x<=D) and np.array_equal(A@x,D*b):
            print('exact primal',Fraction(-int(c@x),D),'denominator',D,'support',np.count_nonzero(x))
        else: print('common-denominator check failed')
    else: print('large primal denominator')
    for D in (1,2,4,8,16,24,48,120,720,5040,10000000):
        y=np.rint(D*r.eqlin.marginals).astype(np.int64)
        ub=Fraction(-int(b@y+np.minimum(D*c-A.T@y,0).sum()),D)
        if ub<1:
            print('exact dual upper bound',ub,'scale',D,'nonzeros',np.count_nonzero(y))
            break
'''
with open(os.path.join(work,'stars.py'),'x') as out: out.write(src)
print('module directory',work,flush=True)
exec(src)
run(2,3,35)
run(2,5,80)
```
