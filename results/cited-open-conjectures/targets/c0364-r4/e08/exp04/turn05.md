```python
from ctypes import CDLL, CFUNCTYPE, c_void_p, c_int, c_uint, c_long, c_char_p
from ctypes.util import find_library
from itertools import combinations_with_replacement
from collections import Counter
from functools import reduce
from math import gcd
import base64, json, zlib
import numpy as np
import sympy as sp

# Use ISL's coefficient API, avoiding expression-string parsing altogether.
lib = CDLL(find_library("isl"))
P,I,U = c_void_p,c_int,c_uint
def fn(n, ret, *args):
    f=getattr(lib,"isl_"+n)
    f.restype,f.argtypes=ret,args
    return f
ctx=fn("ctx_alloc",P)()
read=fn("basic_set_read_from_str",P,P,c_char_p)
space=fn("basic_set_get_space",P,P)
local=fn("local_space_from_space",P,P)
alloc=fn("constraint_alloc_inequality",P,P)
setc=fn("constraint_set_coefficient_si",P,P,I,I,I)
add=fn("basic_set_add_constraint",P,P,P)
proj=fn("basic_set_project_out",P,P,I,U,U)
red=fn("basic_set_remove_redundancies",P,P)
rat=fn("basic_set_is_rational",I,P)
dim=fn("basic_set_dim",I,P,I)
free=fn("basic_set_free",P,P)
freec=fn("constraint_free",P,P)
freev=fn("val_free",P,P)
num=fn("val_get_num_si",c_long,P)
den=fn("val_get_den_si",c_long,P)
coeff=fn("constraint_get_coefficient_val",P,P,I,I)
konst=fn("constraint_get_constant_val",P,P)
iseq=fn("constraint_is_equality",I,P)
CB=CFUNCTYPE(I,P,P)
foreach=fn("basic_set_foreach_constraint",I,P,CB,P)
def prim(r):
    r=tuple(map(int,r))
    g=reduce(gcd,map(abs,r),0)
    return tuple(x//g for x in r) if g>1 else r
def region(rows,n,elim=0):
    p=read(ctx,("{ rat: ["+",".join("u"+str(i) for i in range(n))+"] }").encode())
    assert p and rat(p)==1
    for r in rows:
        c=alloc(local(space(p)))
        for j,v in enumerate(r):
            if v:
                c=setc(c,3,j,int(v))
        p=add(p,c)
        assert p
    if elim:
        p=proj(p,3,n-elim,elim)
    p=red(p)
    assert p and rat(p)==1 and dim(p,4)==0
    out=[]
    def iv(v):
        assert v and den(v)==1
        x=num(v)
        freev(v)
        return x
    @CB
    def take(c,_):
        eq=iseq(c)
        r=prim(iv(coeff(c,3,i)) for i in range(n-elim))
        constant=iv(konst(c))
        freec(c)
        if constant or eq<0:
            return -1
        out.append(r)
        if eq:
            out.append(tuple(-v for v in r))
        return 0
    assert foreach(p,take,None)==0
    free(p)
    return sorted(set(out))

# Boundaries: A=(a,b,c), B=(d,e,f), R of length six with R[0] eliminated.
# x,y,z,t are counts of 2 in row 2, 2 and 3 in row 3, and 3 in row 4.
a,b,c,d,e,f,r1,r2,r3,r4,r5,x,y,z,t=np.eye(15,dtype=np.int64)
zero=0*a
A=[a,b,c,zero,zero,zero]
R=[a+b+c+d+e+f-r1-r2-r3-r4-r5,r1,r2,r3,r4,r5]
D=[r-p for r,p in zip(R,A)]
s=f-D[5]-z-t
v=e-x-y-D[4]+s
rows=[(D[0],zero,zero),(D[1]-x,x,zero),(D[2]-y-z,y,z),
      (D[3]-v-t,v,t),(zero,D[4]-s,s),(zero,zero,D[5])]
ineq=[a-b,b-c,c,d-e,e-f,f,R[-1]]+[i-j for i,j in zip(R,R[1:])]
prev=seen=[zero,zero,zero]
for i,row in enumerate(rows):
    ineq.extend(row)
    for k in (1,2):
        ineq.append(seen[k-1]-seen[k]-row[k])
    if i:
        for k in range(3):
            ineq.append(A[i-1]-A[i]+sum(prev[:k])-sum(row[:k+1]))
    seen=[p+q for p,q in zip(seen,row)]
    prev=row
assert all(not np.any(q) for q in (seen[0]-d,seen[1]-e,seen[2]-f))
ineq=sorted(set(prim(r) for r in ineq if any(r)))
S=region(ineq,15,4)
W=[]
for j in range(4):
    perm=list(range(11))+[11+j]+[11+i for i in range(4) if i!=j]
    bounds=region([tuple(r[i] for i in perm) for r in ineq],15,3)
    lower=[r for r in bounds if r[-1]>0]
    upper=[r for r in bounds if r[-1]<0]
    widths={prim(-u[-1]*l[i]+l[-1]*u[i] for i in range(11)) for l in lower for u in upper}
    wr=region([r+(0,) for r in S]+[r+(-1,) for r in sorted(widths)],12)
    W.append(sorted({prim(r[:-1]) for r in wr if r[-1]<0}))
    print("coordinate",j,"lower",len(lower),"upper",len(upper),"width forms",len(W[-1]),flush=True)
def blob(x):
    return base64.b85encode(zlib.compress(json.dumps(x,separators=(",",":")).encode(),9)).decode()
print("Fallback support/width predicate",blob([S,W]),flush=True)

# Exact double description. The face where a coordinate width vanishes
# is a union of faces of the support cone. Intersect the four such unions
# to get just one list of maximal multiplicity-one faces.
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
inds=sp.Matrix(S).T.rref()[1]
assert len(inds)==11
init=[S[i] for i in inds]
mat=sp.Matrix(init).inv()
rays=[]
for j in range(11):
    col=mat[:,j]
    l=sp.ilcm(*[v.q for v in col])
    rays.append((prim(v*l for v in col),2047^(1<<j)))
rest=[f for i,f in enumerate(S) if i not in inds]
idx=11
while rest:
    def cost(f):
        vals=[dot(f,r) for r,m in rays]
        return sum(x<0 for x in vals)*sum(x>0 for x in vals)
    f=min(rest,key=cost)
    rest.remove(f)
    vals=[dot(f,r) for r,m in rays]
    pos=[i for i,v in enumerate(vals) if v>0]
    neg=[i for i,v in enumerate(vals) if v<0]
    out=[(r,m if vals[i]>0 else m|(1<<idx)) for i,(r,m) in enumerate(rays) if vals[i]>=0]
    for i in pos:
        r,m=rays[i]
        for j in neg:
            s,n=rays[j]
            face=m&n
            if face.bit_count()<9 or any(k!=i and k!=j and face&~h==0 for k,(_,h) in enumerate(rays)):
                continue
            q=prim(vals[i]*b-vals[j]*a for a,b in zip(r,s))
            out.append((q,face|(1<<idx)))
    rays=out
    idx+=1
V=[r for r,m in rays]
assert len(set(V))==len(V) and all(dot(f,r)>=0 for r in V for f in S)
def mask(f):
    return sum(1<<j for j,r in enumerate(V) if dot(f,r)==0)
def maximal(ms):
    out=[]
    for m in sorted(set(ms),key=int.bit_count,reverse=True):
        if not any(m&~n==0 for n in out):
            out.append(m)
    return out
faces=[(1<<len(V))-1]
for w in W:
    zz=maximal(map(mask,w))
    faces=maximal(m&n for m in faces for n in zz)
sm=[mask(f) for f in S]
F=[]
for m in faces:
    forms=[f for f,n in zip(S,sm) if m&~n==0]
    assert forms
    q=prim(map(sum,zip(*forms)))
    assert mask(q)==m
    F.append(q)
F.sort()
print("support facets",len(S),"extreme rays",len(V),"maximal point faces",len(F),flush=True)
print("Compact predicate [support S, amplification F]:",blob([S,F]),flush=True)

def tableau_count(A,B,R):
    if any(v>w for v,w in zip(A,R)):
        return 0
    cells=[(i,j) for i in range(6) for j in range(R[i],A[i] if i<3 else 0,-1)]
    used=[0,0,0]
    fill={}
    def rec(k):
        if k==len(cells):
            return 1
        i,j=cells[k]
        ans=0
        for z in range(fill.get((i-1,j),-1)+1,fill.get((i,j+1),2)+1):
            if used[z]>=B[z] or (z and used[z]>=used[z-1]):
                continue
            fill[i,j]=z
            used[z]+=1
            ans+=rec(k+1)
            used[z]-=1
            del fill[i,j]
        return ans
    return rec(0)
def parts(n,k,m):
    if not k:
        if n==0:
            yield ()
        return
    for u in range(min(n,m),(n+k-1)//k-1,-1):
        for r in parts(n-u,k-1,u):
            yield (u,)+r
ma=np.array(S)
mb=np.array(F)
stat=Counter()
shapes=[(a,b,c) for a in range(1,5) for b in range(1,a+1) for c in range(1,b+1)]
for A,B in combinations_with_replacement(shapes,2):
    for R in parts(sum(A)+sum(B),6,A[0]+B[0]):
        pt=A+B+R[1:]
        pred=0 if min(ma@pt)<0 else 1+int(min(mb@pt)>0)
        exact=tableau_count(A,B,R)
        assert pred==min(exact,2),(A,B,R,pred,exact)
        stat[pred]+=1
print("Independent LR tableau checks of compact predicate, 0/1/at least 2:",dict(stat),flush=True)
```
