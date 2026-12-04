```python
import ctypes as C, ctypes.util, itertools as it, time
from collections import Counter
import numpy as np

P=[(i,j) for j in range(7) for i in range(7-j)]
idx={p:k for k,p in enumerate(P)}
inner=[p for p in P if min(*p,6-sum(p))>0]
assert len(inner)==10
def add(p,q): return (p[0]+q[0],p[1]+q[1])
rh=[]
for a,b in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for p in P:
        q,r=add(p,a),add(p,b); s=add(q,b)
        if all(v in idx for v in (q,r,s)):
            row=np.zeros(len(P),dtype=np.int16)
            for v,k in ((q,1),(r,1),(p,-1),(s,-1)): row[idx[v]]+=k
            rh.append(row)
A=np.array(rh)
assert A.shape==(45,28)

def rot(p,n):
    i,j=p
    for _ in range(n): i,j=6-i-j,i
    return i,j
def loss(m):
    l=s=0
    for i in range(5):
        l=0 if m>>i&1 else l+1
        s+=l
    return s
def rev(m): return int(f"{m:05b}"[::-1],2)
def faces(d):
    return [f for f in it.combinations_with_replacement(range(32),3)
            if sum(map(loss,f))==10-d and f<=tuple(sorted(map(rev,f)))]

def fiber(f):
    # A flat boundary segment forces all parallel unit edges in its
    # inward equilateral triangle to have the same slope (interlacing).
    parent=list(range(11))
    def root(k):
        while parent[k]!=k: k=parent[k]
        return k
    def vertex(p): return 1+inner.index(p) if p in inner else 0
    for n,m in enumerate(f):
        breaks=[0]+[k+1 for k in range(5) if m>>k&1]+[6]
        for l,r in zip(breaks,breaks[1:]):
            for j in range(1,r-l):
                for i in range(l,r-j):
                    a,b=[vertex(rot((t,j),n)) for t in (i,i+1)]
                    parent[root(a)]=root(b)
    roots=sorted({root(i) for i in range(1,11)}-{root(0)})
    E=np.zeros((28,len(roots)),dtype=np.int16)
    for k,p in enumerate(inner,1):
        if root(k)!=root(0): E[idx[p],roots.index(root(k))]=1
    assert len(roots)==10-sum(map(loss,f))
    return A@E

Z=C.CDLL(ctypes.util.find_library("z3"))
def fn(n,ret,*args):
    v=getattr(Z,"Z3_"+n); v.restype=ret; v.argtypes=args; return v
ptr=C.c_void_p
cfg=fn("mk_config",ptr); dc=fn("del_config",None,ptr)
ctx=fn("mk_context",ptr,ptr); dx=fn("del_context",None,ptr)
ev=fn("eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
def solve(script,ms):
    c=cfg(); x=ctx(c); dc(c)
    try: return ev(x,(f"(set-option :timeout {ms})\n"+script+"\n(check-sat)").encode()).decode().strip()
    finally: dx(x)
def lin(row,p):
    ss=[f"{p}{i}" if k==1 else f"(- {p}{i})" if k==-1 else f"(* {int(k)} {p}{i})"
        for i,k in enumerate(row) if k]
    return "0" if not ss else ss[0] if len(ss)==1 else "(+ "+" ".join(ss)+")"
def OR(ss): return "false" if not ss else ss[0] if len(ss)==1 else "(or "+" ".join(ss)+")"

def query(f,ms):
    B=fiber(f); d=B.shape[1]; q=[]
    def decl(x): q.append(f"(declare-const {x} Real)")
    def ass(x): q.append(f"(assert {x})")
    for j in range(28): decl(f"h{j}")
    for j in range(d): decl(f"u{j}")
    # Subtract an integral affine function to fix these three values.
    for p in [(0,0),(1,0),(0,1)]: ass(f"(= h{idx[p]} 0)")
    for r,(a,b) in enumerate(zip(A,B)):
        q.append(f"(define-fun s{r} () Real {lin(a,'h')})")
        ass(f"(>= s{r} 0)")
        if b.any():
            # A d-dimensional fiber has a relative-interior point strictly
            # improving every zero slack with nonconstant restriction.
            ass(f"(or (>= s{r} 1) (>= {lin(b,'u')} 1))")
    for n,m in enumerate(f):
        for j in range(1,6):
            row=np.zeros(28,dtype=int)
            for t,k in [(j,2),(j-1,-1),(j+1,-1)]: row[idx[rot((t,0),n)]]=k
            op,k=(">=",1) if m>>(j-1)&1 else ("=",0)
            ass(f"({op} {lin(row,'h')} {k})")
    # Use the lexicographically least integral hive. Negative lex moves
    # must all fail; with base <=3, at most two positive moves can succeed.
    # No upper bound on the partitions or the hive entries.
    moves=np.array(list(it.product((-1,0,1),repeat=d)),dtype=np.int16)
    V=moves@B.T
    chosen=[]
    for sign in (-1,1):
        group=[]
        for i,w in enumerate(moves):
            nz=np.flatnonzero(w)
            if not len(nz) or w[nz[0]]!=sign: continue
            neg=np.flatnonzero(V[i]<0)
            key=tuple((int(j),int(-V[i,j])) for j in neg)
            group.append((sum(k for j,k in key),len(key),key,i))
        group.sort()
        chosen+= [(sign,key) for _,_,key,_ in group[:220]]
    possible=[]
    for t,(sign,key) in enumerate(chosen):
        blocked=OR([f"(<= s{j} {k-1})" for j,k in key])
        if sign==-1: ass(blocked)
        else:
            q.append(f"(declare-const m{t} Bool)")
            ass(f"(or m{t} {blocked})")
            possible.append(f"m{t}")
    ass("((_ at-most 2) "+" ".join(possible)+")")
    return solve("\n".join(q),ms)

start=time.monotonic()
for d in (6,7,8,9,10):
    res=Counter(); proved=[]
    for f in faces(d):
        if time.monotonic()-start>252: break
        v=query(f,2300)
        res[v]+=1
        if v=="unsat": proved.append(f)
        if sum(res.values()) in (1,10,30,60):
            print("progress",d,f,dict(res),flush=True)
    print("dimension",d,"results",dict(res),"excluded",proved,flush=True)
```
