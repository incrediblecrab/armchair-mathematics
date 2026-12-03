```python
import os, sys, time, ctypes.util, shutil
work="/tmp/schett_residues_7_azaytv"
sys.path.insert(0,work)
from experiment import *
start=time.monotonic()
print("sizes 14..17:",small(14,17),"seconds",round(time.monotonic()-start,2),flush=True)
large_src=r'''
from experiment import *
def oneblock(r):
    # L_(r-1)(x) and C_r(y), C_r(z) in the Lagrange coefficient.
    A=[comb(r-1-j,j) for j in range((r-1)//2+1)]
    B=[r*comb(r-j,j)//(r-j) for j in range(r//2+1)]
    F={}
    for j,u in enumerate(A):
        for k in range(max(0,r-1-j-r//2),min(r//2,r-1-j)+1):
            l=r-1-j-k
            c,h=divmod(u*B[k]*B[l],r)
            assert h==0
            F[r-1-2*j,r-2*k,r-2*l]=c
    return F
def single(F):
    G={}
    for v,w in F.items():
        for j,c in enumerate(v):
            if c:
                e=[a+1 for a in v]; e[j]-=2
                t=tuple(e); G[t]=G.get(t,0)+c*w
    return G
def large_rows(r,k):
    F=oneblock(r)
    for _ in range(k): F=single(F)
    return rows(F,r+k)
cases=[(130,0),(124,6),(212,0),(200,12),(591,0),(585,6),(613,0),(601,12)]
'''
with open(os.path.join(work,"large.py"),"x") as f: f.write(large_src)
exec(large_src)
assert all(oneblock(r)==insert({(1,0,0):1},r) for r in range(1,18))
assert all(single(oneblock(r))==insert(oneblock(r),1) for r in range(1,13))
print("local arithmetic:",{k:ctypes.util.find_library(k) for k in ("gmp","gmpxx","flint","mpfr","arb")},"compilers:",[k for k in ("gcc","g++") if shutil.which(k)],flush=True)
for r,k in cases:
    P=large_rows(r,k)
    S=Counter()
    for i,p in enumerate(P):
        if not any(p) or len(p)>22 or len(p)==1: continue
        d=len(p)-1
        if i+1<len(P) and any(P[i+1]):
            e,g=index(p,P[i+1]); S['adj']+=1
            if e!=d-g: print("adj failure",r,k,i,e,g)
        if i:
            e,g=index(p,lower(P[i-1],(r+k)%2)); S['lower']+=1
            if e!=g-d: print("lower failure",r,k,i,e,g)
    print((r,k),len(P),S,"seconds elapsed",round(time.monotonic()-start,2),flush=True)
```
