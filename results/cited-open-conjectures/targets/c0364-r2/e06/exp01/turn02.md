```python
from pathlib import Path
import sys, time
w=Path("/tmp/ktt7-boitr_87")
sys.path.insert(0,str(w))
code=r'''
from exp import *
import ctypes as C, ctypes.util
from math import gcd
from functools import reduce
from scipy.optimize import linprog

lib=C.CDLL(ctypes.util.find_library("isl"))
ptr=C.c_void_p
def bind(name,ret,*args):
    f=getattr(lib,"isl_"+name); f.restype=ret; f.argtypes=list(args); return f
ctx=bind("ctx_alloc",ptr)()
read=bind("basic_set_read_from_str",ptr,ptr,C.c_char_p)
red=bind("basic_set_remove_redundancies",ptr,ptr)
detect=bind("basic_set_detect_equalities",ptr,ptr)
eqs=bind("basic_set_equalities_matrix",ptr,ptr,*([C.c_int]*4))
ineqs=bind("basic_set_inequalities_matrix",ptr,ptr,*([C.c_int]*4))
nrows=bind("mat_rows",C.c_int,ptr)
elem=bind("mat_get_element_val",ptr,ptr,C.c_int,C.c_int)
ival=bind("val_get_num_si",C.c_long,ptr)
vfree=bind("val_free",ptr,ptr)
mfree=bind("mat_free",ptr,ptr)
bfree=bind("basic_set_free",ptr,ptr)
def norm(A):
    return A//np.gcd.reduce(abs(A),axis=1)[:,None]
def form(row):
    return "".join(("%+d"%int(v))+"x"+str(i) for i,v in enumerate(row) if v) or "0"
def facets(t):
    ids=supports(t); k=len(ids)
    A=horns()[0][:,ids]
    if np.any(~A.any(axis=1)): return None
    pr=[]
    for r in range(1,7):
        B=np.unique(A[[len(I)==r for I,_,_ in horns()[1]]],axis=0)
        B=B[np.argsort(B.sum(axis=1),kind="stable")]
        keep=np.empty_like(B); m=0
        for b in B:
            if m and np.any(np.all(keep[:m]<=b,axis=1)): continue
            keep[m]=b;m+=1
        pr.extend(keep[:m])
    U=np.unique(norm(np.vstack([pr,np.eye(k,dtype=int)])),axis=0)
    ss="{ ["+",".join("x"+str(i) for i in range(k))+"] : "+" and ".join(form(row)+">=0" for row in U)+" }"
    b=read(ctx,ss.encode()); assert b
    b=red(detect(b)); assert b
    e=eqs(b,0,1,3,4)
    if nrows(e):
        mfree(e); bfree(b);return None
    mfree(e)
    h=ineqs(b,0,1,3,4); R=[]
    for i in range(nrows(h)):
        rr=[]
        for j in range(k+1):
            v=elem(h,i,j);rr.append(ival(v));vfree(v)
        assert rr[0]==0
        R.append(rr[1:])
    mfree(h); bfree(b)
    F=norm(np.array(R,dtype=int)); u=set(map(tuple,U))
    assert all(tuple(x) in u for x in F)
    return F

@lru_cache(None)
def allseeds():
    S=np.load(__file__.replace("fac.py","seeds.npy"))
    bits=np.arange(6)
    return ((S[:,:,None]>>bits)&1).reshape(len(S),18)
def local(t,F):
    ids=supports(t); a=allseeds()
    S=a[np.all(a<=np.array(sum(map(gaps,t),())),axis=1)][:,ids]
    J=np.asarray(ids)%6+1
    step=np.where(np.any(np.all((F[None,:,:]-np.arange(7)[:,None,None]*J)%7==0,axis=2),axis=0),7,1)
    H=S@F.T
    assert np.all(H%step==0) and np.all(H>=0)
    D=H//step
    return S,D,step
'''
(w/"fac.py").write_text(code)
from fac import *
from collections import Counter
import random
P=patterns()
rng=random.Random(763)
samples=sorted(P,key=lambda z:(len(supports(z[1])),z))[:4]+[rng.choice([z for z in P if z[0]==d]) for d in range(7,14)]
for d,t in samples:
    st=time.monotonic(); F=facets(t)
    if F is None: print(d,t,"no strict point");continue
    S,D,step=local(t,F)
    if len(S):
        multi=(D>1).sum(axis=1)
        print(d,t,"facets",len(F),"binary seeds",len(S),"min #exclusion literals",min(multi),
              "best sizes",sorted(Counter(multi).items())[:4],"sec",round(time.monotonic()-st,3),flush=True)
    else: print(d,t,len(F),"no binary seed")
```

