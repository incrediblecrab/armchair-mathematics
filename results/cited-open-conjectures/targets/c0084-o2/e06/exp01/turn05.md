```python
import ctypes as C, ctypes.util, time
from functools import lru_cache
from collections import Counter
import numpy as np

def mv(M,p):
    a,b,c,d=M; x,y=p
    return a*x+b*y,c*x+d*y
def mm(M,N):
    a,b,c,d=M; e,f,g,h=N
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
Id=(1,0,0,1); s1=(-1,0,3,1); s2=(1,1,0,-1); st=(1,0,-3,-1)
F=[Id]
for m in F:
    for s in (s1,s2):
        n=mm(m,s)
        if n not in F: F.append(n)
mr=[[F.index(mm(m,s)) for m in F] for s in (st,s1,s2)]
D=[mv(m,(0,1)) for m in F]
H=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
H=H+tuple((-a,-b) for a,b in H)
stride=[tuple(max(i*x+j*y for x,y in (mv(m,p) for m in F)) for i,j in H) for p in ((1,0),(0,1))]
inf=-10000
shift=np.array([[D[f] if i==0 else (0,0) for f in mr[i]] for i in range(3)],dtype=np.int16)@np.array(H,dtype=np.int16).T
A=np.full((12,12),inf,dtype=np.int16); A[0,:]=0
lookup={(0,0,0):A}; layer=[(0,0,0)]
for L in range(54):
    nxt=[]
    for a,b,f in layer:
        P=lookup[a,b,f]
        for i in range(3):
            c,d=D[f] if i==0 else (0,0)
            w=(a+c,b+d,mr[i][f])
            if w in lookup: continue
            R=P[mr[i]]
            lookup[w]=np.maximum(P,np.where(R==inf,inf,R+shift[i]))
            nxt.append(w)
    layer=nxt

@lru_cache(None)
def dom(p):
    for j,M in enumerate(F):
        n,m=mv(M,p)
        if n>=0 and m>=0: return j,n,m
    assert False
@lru_cache(None)
def bounds(p,f):
    j,n,m=dom(p)
    g=next(M for M in F if mm(F[j],M)==Id)
    x,y=mv(g,(min(3,n),min(3,m)))
    P=lookup[x,y,f].astype(int)
    K=np.array(stride[0])*max(0,n-3)+np.array(stride[1])*max(0,m-3)
    return tuple(None if R[0]==inf else tuple(map(int,R+K)) for R in P)
def length(p,f):
    c,d=mv(F[f],(1,1)); a,b=p
    return sum(abs((i*(7*a+c)+j*(7*b+d))//7) for i,j in H[:6])
lib=C.CDLL(ctypes.util.find_library("isl"))
def bind(name,R,*args):
    fn=getattr(lib,"isl_"+name); fn.restype=R; fn.argtypes=list(args); return fn
vp=C.c_void_p
ctx=bind("ctx_alloc",vp)()
read=bind("set_read_from_str",vp,vp,C.c_char_p)
empty=bind("set_is_empty",C.c_int,vp)
free=bind("set_free",vp,vp)
stats=Counter()
@lru_cache(None)
def unioncheck(Z,A,B,un,um):
    if Z is None:
        assert A is B is None
        return
    if A==Z or B==Z:
        other=B if A==Z else A
        assert other is None or all(x<=z for x,z in zip(other,Z))
        stats["one operand suffices"]+=1
        return
    assert A and B and tuple(map(max,A,B))==Z,(Z,A,B)
    # A missing point must violate a *strictly tighter* bound of each operand.
    terms=[f"({a}p + {b}q - {stride[0][j]*un}u - {stride[1][j]*um}v)" for j,(a,b) in enumerate(H)]
    clauses=["u>=0","v>=0"]+[f"{e}<={z}" for e,z in zip(terms,Z)]
    for P in (A,B):
        clauses+=["("+" or ".join(f"{e}>{c}" for e,c,z in zip(terms,P,Z) if c<z)+")"]
    text="{ [p,q,u,v] : "+" and ".join(clauses)+" }"
    obj=read(ctx,text.encode())
    assert obj,text
    status=empty(obj); free(obj)
    assert status==1,(Z,A,B,un,um,text)
    stats["integer union emptiness checks"]+=1

start=time.monotonic()
cap=6
templates=rows=0
for n in range(cap+1):
    for m in range(cap+1):
        un=int(n==cap); um=int(m==cap)
        for g in F:
            p=mv(g,(n,m))
            for f in range(12):
                l=length(p,f)
                if not l: continue
                for i in (1,2,0):
                    dx,dy=D[f] if i==0 else (0,0)
                    pp=(p[0]+dx,p[1]+dy); ff=mr[i][f]
                    if length(pp,ff)+1==l: break
                else: assert False
                # The two base points stay in these chambers under all active
                # strides. Their lengths gain identical slopes because no
                # affine-root floor changes sign in a direction of growth.
                for base,h in ((p,f),(pp,ff)):
                    J,N,M=dom(base)
                    c,d=mv(F[h],(1,1))
                    for active,e in ((un,(1,0)),(um,(0,1))):
                        if not active: continue
                        delta=mv(g,e)
                        assert mv(F[J],delta)==e and (N if e==(1,0) else M)>=3
                        for a,b in H[:6]:
                            k=(a*(7*base[0]+c)+b*(7*base[1]+d))//7
                            assert k*(a*delta[0]+b*delta[1])>=0
                Z=bounds(p,f); prev=bounds(pp,ff)
                for h in range(12):
                    k=mr[i][h]
                    B=prev[k]
                    if B and i==0:
                        x,y=D[k]
                        B=tuple(c+a*x+b*y for c,(a,b) in zip(B,H))
                    unioncheck(Z[h],prev[h],B,un,um)
                    rows+=1
                templates+=1
    print("finished n =",n,"time",round(time.monotonic()-start,1),flush=True)
assert bounds((0,0),0)==((0,)*12,)+(None,)*11
print("unbounded Bruhat predicate: verified identity and right-descent recursion")
print("templates, finite-part fibers, distinct checks:",templates,rows,dict(stats),unioncheck.cache_info())
```
