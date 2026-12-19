```python
from ctypes import CDLL, CFUNCTYPE, c_void_p, c_char_p, c_int, c_uint, c_long
from ctypes.util import find_library
from functools import reduce, lru_cache
from itertools import product, combinations_with_replacement
from collections import Counter
from math import gcd
import numpy as np
import json, zlib, base64

# Derive an exact, reusable predicate for amplification in the LEFT factor.
# For feasible integral (A,B,R), multiplicity one is equivalent to the real
# tableau polytope being a point: a nontrivial rational segment gives two
# tableaux at some dilation, contradicting Fulton's multiplicity-one theorem.
# Use rational projection to compute the widths of its four free coordinates.
lib = CDLL(find_library("isl"))
P, I, U = c_void_p, c_int, c_uint
def fn(n, ret, *args):
    f = getattr(lib,"isl_"+n)
    f.restype, f.argtypes = ret, args
    return f
ctx = fn("ctx_alloc",P)()
read = fn("basic_set_read_from_str",P,P,c_char_p)
proj = fn("basic_set_project_out",P,P,I,U,U)
reduce_set = fn("basic_set_remove_redundancies",P,P)
free = fn("basic_set_free",P,P)
freec = fn("constraint_free",P,P)
freev = fn("val_free",P,P)
num = fn("val_get_num_si",c_long,P)
den = fn("val_get_den_si",c_long,P)
coeff = fn("constraint_get_coefficient_val",P,P,I,I)
konst = fn("constraint_get_constant_val",P,P)
iseq = fn("constraint_is_equality",I,P)
israt = fn("basic_set_is_rational",I,P)
CB = CFUNCTYPE(I,P,P)
foreach = fn("basic_set_foreach_constraint",I,P,CB,P)
def form(row, names):
    return " + ".join(f"({int(v)})*{n}" for v,n in zip(row,names) if v) or "0"
def region(rows, names, eliminate=0):
    # All coefficients are integral and homogeneous.
    def expr(row):
        return " ".join(("+" if v>0 else "-")+str(abs(int(v)))+"*"+n
                        for v,n in zip(row,names) if v) or "0"
    text = "{ rat: ["+",".join(names)+"] : "+" and ".join(expr(r)+" >= 0" for r in rows)+" }"
    p = read(ctx,text.encode())
    assert p and israt(p)==1
    n = len(names)-eliminate
    if eliminate:
        p = proj(p,3,n,eliminate)
    p = reduce_set(p)
    assert p
    out=[]
    def intval(v):
        assert v and den(v)==1
        z=num(v)
        freev(v)
        return z
    @CB
    def take(c,_):
        eq = iseq(c)
        r = tuple(intval(coeff(c,3,j)) for j in range(n))
        constant=intval(konst(c))
        freec(c)
        if constant or eq<0:
            return -1
        out.append(r)
        if eq:
            out.append(tuple(-x for x in r))
        return 0
    assert foreach(p,take,None)==0
    free(p)
    return sorted(set(out))

names="a b c d e f r1 r2 r3 r4 r5 x y z t".split()
unit=np.eye(15,dtype=np.int64)
a,b,c,d,e,f,r1,r2,r3,r4,r5,x,y,z,t=unit
zero=0*a
A=[a,b,c,zero,zero,zero]
R=[a+b+c+d+e+f-r1-r2-r3-r4-r5,r1,r2,r3,r4,r5]
D=[r-p for r,p in zip(R,A)]
s=f-D[5]-z-t
v=e-x-y-D[4]+s
rows=[
    (D[0],zero,zero),
    (D[1]-x,x,zero),
    (D[2]-y-z,y,z),
    (D[3]-v-t,v,t),
    (zero,D[4]-s,s),
    (zero,zero,D[5])]
ineq=[a-b,b-c,c,d-e,e-f,f,R[-1]]+[i-j for i,j in zip(R,R[1:])]
prev=[zero,zero,zero]
seen=[zero,zero,zero]
for i,row in enumerate(rows):
    ineq.extend(row)
    for k in (1,2):
        ineq.append(seen[k-1]-seen[k]-row[k])
    if i:
        for k in range(3):
            ineq.append(A[i-1]-A[i]+sum(prev[:k])-sum(row[:k+1]))
    seen=[p+q for p,q in zip(seen,row)]
    prev=row
assert all(not np.any(v) for v in (seen[0]-d,seen[1]-e,seen[2]-f))
ineq=sorted(set(tuple(map(int,r)) for r in ineq if any(r)))
support=region(ineq,names,4)
def primitive(r):
    g=reduce(gcd,map(abs,r),0)
    return tuple(v//g for v in r) if g else tuple(r)
support=sorted(set(map(primitive,support)))
width=[]
for j in range(4):
    perm=list(range(11))+[11+j]+[11+i for i in range(4) if i!=j]
    bounds=region([tuple(r[i] for i in perm) for r in ineq],
                  [names[i] for i in perm],3)
    lower=[r for r in bounds if r[-1]>0]
    upper=[r for r in bounds if r[-1]<0]
    assert lower and upper
    W={primitive(tuple(-u[-1]*l[i]+l[-1]*u[i] for i in range(11)))
       for l in lower for u in upper}
    # Width is positive iff every W-form is positive. Simplify the AND
    # on the support cone, retaining the equivalence (not the width value).
    red=region([r+(0,) for r in support]+[r+(-1,) for r in W],
               names[:11]+["w"])
    w=sorted({primitive(r[:-1]) for r in red if r[-1]<0})
    assert w
    width.append(w)
    print("coordinate",names[11+j],"lower/upper bounds",len(lower),len(upper),
          "distinct width tests",len(W),"reduced",len(w),flush=True)

# Independent exact check of the point-versus-positive-width classification.
def tableau_count(A,B,R):
    cells=[(i,j) for i in range(6) for j in range(R[i],A[i] if i<3 else 0,-1)]
    if len(cells)!=sum(B):
        return 0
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
    for v in range(min(n,m), (n+k-1)//k-1, -1):
        for r in parts(n-v,k-1,v):
            yield (v,)+r

allforms=sorted(set(support).union(*map(set,width)))
index={f:i for i,f in enumerate(allforms)}
S=[index[r] for r in support]
W=[[index[r] for r in w] for w in width]
matrix=np.array(allforms,dtype=np.int64)
stat=Counter()
shapes=[(a,b,c) for a in range(1,5) for b in range(1,a+1) for c in range(1,b+1)]
for A,B in combinations_with_replacement(shapes,2):
    for R in parts(sum(A)+sum(B),6,A[0]+B[0]):
        val=matrix @ np.array(A+B+R[1:])
        pred=0 if min(val[S])<0 else 1+int(any(min(val[w])>0 for w in W))
        exact=tableau_count(A,B,R)
        assert pred==min(exact,2),(A,B,R,pred,exact)
        stat[pred]+=1
print("Independent base checks, 0/1/at least 2:",dict(stat),flush=True)
blob=base64.b85encode(zlib.compress(json.dumps([allforms,S,W],separators=(",",":")).encode(),9)).decode()
print("Support forms",len(S),"total shared forms",len(allforms),
      "encoded exact predicate [forms,support indices,width index lists]:",blob,flush=True)
```
