```python
import os, tempfile
helper = r'''
from math import comb, lcm
from functools import reduce, lru_cache
from collections import Counter, defaultdict
import numpy as np
import sympy as sp
from scipy.optimize import linprog
exec(compile(open("/tmp/ternary_cwe_gim_fu19.py").read(), "ordinary_cwe", "exec"))

def partitions(n,lo=1,path=(),odds=0):
    if n==0:
        if odds>=20: yield path
        return
    if odds+n//lo<20: return
    for m in range(lo,n+1):
        yield from partitions(n-m,m,path+(m,),odds+(m%2))

def moments(p):
    return sum(m*(m-1) for m in p),sum(comb(m,3) for m in p)

# H nonnegative direction counts have total mass H=q//2.
# For constraints A_i h >= b_i, a Farkas certificate is a nonnegative
# combination whose RHS exceeds H times its largest column entry.
# Discover the combination in floating point; verify only in integer arithmetic.
def separator(mat,vol,q,exact):
    H=q//2
    rows=[]
    for i in range(1,len(vol)):
        rhs=q*exact.get(i,0)-int(vol[i])
        rows.append((i,1,rhs))
        if i in exact: rows.append((i,-1,-rhs))
    D=np.array([[sg*(H*int(a))-b for a in mat[i,1:]]
                for i,sg,b in rows],dtype=object)
    den=np.array([max(1,max(abs(x) for x in row)) for row in D],dtype=object)
    An=np.array(D/den[:,None],float).T
    k=len(rows)
    r=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[An,-np.ones(An.shape[0])],
              b_ub=np.zeros(An.shape[0]),A_eq=[np.r_[np.ones(k),0]],
              b_eq=[1],bounds=[(0,None)]*k+[(None,None)],method="highs")
    if not r.success: raise RuntimeError(r.message)
    if r.fun>=-1.e-9: return None
    scale=10**12
    terms=[(j,int(round(z*scale))) for j,z in enumerate(r.x[:-1])
           if round(z*scale)>0]
    common=reduce(lcm,(int(den[j]) for j,z in terms),1)
    co=[(j,z*(common//int(den[j]))) for j,z in terms]
    g=reduce(gcd,(z for j,z in co))
    co=[(j,z//g) for j,z in co]
    vals=sum((z*D[j] for j,z in co),np.zeros(D.shape[1],dtype=object))
    if max(vals)>=0: return None
    return [(rows[j][0],rows[j][1]*z) for j,z in co],-int(max(vals))

# One point occurs m times and all N=30-m other points are distinct.
# Translate the repeated point to 0 and restrict homogeneous linear forms
# to the N singles. The resulting code B has dimension d. Its words have
# b=c mod 3, but a need not be congruent to b. B^perp contains 1^N.
# The split enumerator is recovered by appending the m anchor values and
# summing over constant translations. This even marks any odd anchor residue.
@lru_cache(None)
def anchored(N):
    dual=[(a,b,N-a-b) for a in range(N//3+1) for b in range(a,(N-a)//2+1)]
    dual=[(0,0,N)]+[p for p in dual if p!=(0,0,N)]
    primal=[(a,b,N-a-b) for a in range(N+1) for b in range((N-a)//2+1)
            if (N-a-2*b)%3==0 and a!=N]
    vol=[comb(N,a)*comb(N-a,b) for a,b,c in dual]
    # Multiplication by the three Fourier linear factors in Z[omega].
    def col(p):
        u=np.zeros((N+1,N+1),dtype=np.int64)
        w=u.copy(); u[0,0]=1
        for j,k in enumerate(p):
            for _ in range(k):
                rot=((u,w),(-w,u-w),(w-u,-u))
                s,t=rot[j]; ss,tt=rot[-j]
                U=u.copy(); W=w.copy()
                U[1:,:]+=s[:-1,:]; W[1:,:]+=t[:-1,:]
                U[:,1:]+=ss[:,:-1]; W[:,1:]+=tt[:,:-1]
                u,w=U,W
        return [int(2*u[b,c]-w[b,c]) for a,b,c in dual]
    mat=np.array([vol]+[col(p) for p in primal],dtype=np.int64).T
    assert np.all(mat[0,1:]==2) and col((N,0,0))==[2*x for x in vol]
    return dual,primal,mat,vol

def blocked(N):
    m=30-N
    dual=anchored(N)[0]
    ix=lambda a,b,c: dual.index(tuple(sorted((a,b,c))))
    # No zero column, equal or opposite pair, or zero triple.
    exact={ix(N-2,1,1):0}
    for j in sorted({1,2,3}|set(range(15-m,16))):
        exact[ix(N-j,j,0)]=0
    return exact
'''
fd,path=tempfile.mkstemp(prefix="split_cwe_",suffix=".py")
with os.fdopen(fd,"w") as f: f.write(helper)
print("new helper:",path,flush=True)
exec(helper)
ps=list(partitions(30))
A=np.array(M,dtype=np.int64)
for d in range(8):
    surviving=[]
    for p in ps:
        u,w=moments(p)
        if separator(A,v,3**d,{i2:u,i3:w,it:0}) is None:
            surviving.append((u,w))
    print("ordinary rank",d,"exactly excluded",len(ps)-len(surviving),
          "no separator",len(surviving),surviving if len(surviving)<=5 else "",
          flush=True)
for m in range(2,12):
    N=30-m
    dual,primal,mat,vol=anchored(N)
    eq=blocked(N)
    ruled=[]
    for d in range(8):
        sep=separator(mat,vol,3**d,eq)
        if sep is not None: ruled.append(d)
    print("one repeated point: m",m,"odd parts",N+m%2,
          "direction variables",len(primal),"exactly excluded ranks",ruled,
          flush=True)
```
