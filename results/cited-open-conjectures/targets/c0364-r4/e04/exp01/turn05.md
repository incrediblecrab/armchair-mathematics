```python
import ctypes as C, ctypes.util, itertools as it, time, math, hashlib
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import sympy as sp

start=time.monotonic()
P=[(i,j) for j in range(7) for i in range(7-j)]
idx={p:k for k,p in enumerate(P)}
inner=[idx[p] for p in P if min(*p,6-sum(p))>0]
def rot(p,n):
    i,j=p
    for _ in range(n): i,j=6-i-j,i
    return i,j
def add(p,q): return p[0]+q[0],p[1]+q[1]
A=[]
for a,b in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for p in P:
        q,r=add(p,a),add(p,b); s=add(q,b)
        if all(v in idx for v in (q,r,s)):
            row=np.zeros(28,dtype=np.int32)
            for v,k in ((q,1),(r,1),(p,-1),(s,-1)): row[idx[v]]+=k
            A.append(row)
A=np.array(A); assert A.shape==(45,28)

# Two pairs of nonnegative rhombus slacks with identical sum:
# if one pair vanishes, both members of the other pair vanish.
pairs=defaultdict(list)
for i,j in it.combinations(range(45),2):
    pairs[tuple(A[i]+A[j])].append((i,j))
rules=[g for g in pairs.values() if len(g)>1]
G=[]
for n in range(3):
    for j in range(1,6):
        row=np.zeros(28,dtype=np.int32)
        for t,k in ((j,2),(j-1,-1),(j+1,-1)):
            row[idx[rot((t,0),n)]]=k
        assert tuple(row) in pairs
        G.append(row)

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

def geometry(f):
    m=f[0]+32*f[1]+1024*f[2]
    fixed=set()
    for i,row in enumerate(G):
        if not (m>>i&1):
            for pair in pairs[tuple(row)]: fixed.update(pair)
    while True:
        t=len(fixed)
        for group in rules:
            if any(i in fixed and j in fixed for i,j in group):
                for pair in group: fixed.update(pair)
        if t==len(fixed): break
    F=sp.Matrix(A[sorted(fixed)][:,inner].tolist()) if fixed else sp.zeros(0,10)
    cols=[]
    for col in F.nullspace():
        denom=math.lcm(*(int(v.q) for v in col))
        cols.append([int(denom*v) for v in col])
    E=np.array(cols,dtype=np.int32).reshape(-1,10).T
    B=A[:,inner]@E
    assert not fixed or not B[sorted(fixed)].any()
    return m,sorted(fixed),B

Z=C.CDLL(ctypes.util.find_library("z3"))
def fn(n,ret,*args):
    v=getattr(Z,"Z3_"+n); v.restype=ret; v.argtypes=args; return v
ptr=C.c_void_p
cfg=fn("mk_config",ptr); dc=fn("del_config",None,ptr)
ctx=fn("mk_context",ptr,ptr); dx=fn("del_context",None,ptr)
ev=fn("eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
def solve(text,ms):
    c=cfg(); x=ctx(c); dc(c)
    try: return ev(x,(f"(set-option :timeout {ms})\n"+text+"\n(check-sat)").encode()).decode().strip()
    finally: dx(x)
def lin(row,p):
    ss=[f"{p}{i}" if k==1 else f"(- {p}{i})" if k==-1 else f"(* {int(k)} {p}{i})"
        for i,k in enumerate(row) if k]
    return "0" if not ss else ss[0] if len(ss)==1 else "(+ "+" ".join(ss)+")"
def OR(ss): return "false" if not ss else ss[0] if len(ss)==1 else "(or "+" ".join(ss)+")"
@lru_cache(None)
def ternary(d):
    arr=np.array(list(it.product((-1,0,1),repeat=d)),dtype=np.int16)
    return arr[len(arr)//2+1:]  # positive in lex order on the free coordinates

def query(geo,d,ms):
    m,fixed,B=geo
    k=B.shape[1]
    if k<d: return "dimension too small"
    if k>d: return "unresolved rank"
    q=[]
    def decl(x): q.append(f"(declare-const {x} Real)")
    def ass(x): q.append(f"(assert {x})")
    for j in range(28): decl(f"h{j}")
    for j in range(d): decl(f"u{j}")
    for p in [(0,0),(1,0),(0,1)]: ass(f"(= h{idx[p]} 0)")
    for r,(a,b) in enumerate(zip(A,B)):
        q.append(f"(define-fun s{r} () Real {lin(a,'h')})")
        ass(f"({'=' if r in fixed else '>='} s{r} 0)")
        if b.any():
            ass(f"(or (>= s{r} 1) (>= {lin(b,'u')} 1))")
    for j,row in enumerate(G):
        op,t=(">=",1) if m>>j&1 else ("=",0)
        ass(f"({op} {lin(row,'h')} {t})")
    M=ternary(d)
    V=M@B.T.astype(np.int16)
    possible=[]
    for sign in (-1,1):
        neg=np.maximum(-sign*V,0)
        cost=neg.sum(axis=1); width=(neg>0).sum(axis=1)
        order=np.lexsort((np.arange(len(M)),width,cost))[:300]
        cand=[(int(cost[i]),int(width[i]),int(i),1) for i in order]
        # Include longer collinear moves when they require very little slack.
        if sign>0:
            cand.extend((int(cost[i])*q,int(width[i]),int(i),q)
                        for i in order[:50] for q in (2,3))
        for t,(_,_,i,scale) in enumerate(sorted(cand)[:300]):
            js=np.flatnonzero(neg[i])
            blocked=OR([f"(<= s{j} {int(neg[i,j])*scale-1})" for j in js])
            if sign<0: ass(blocked)
            else:
                q.append(f"(declare-const m{t} Bool)")
                ass(f"(or m{t} {blocked})")
                possible.append(f"m{t}")
    ass("((_ at-most 2) "+" ".join(possible)+")")
    return solve("\n".join(q),ms)

geos={f:geometry(f) for d in range(6,11) for f in faces(d)}
print("exact direction-space dimensions after forced-slack closure",
      {d:dict(Counter(geos[f][2].shape[1] for f in faces(d))) for d in range(6,11)},flush=True)
for d in range(6,11):
    status=defaultdict(list)
    for f in faces(d):
        if time.monotonic()-start>267: break
        v=query(geos[f],d,1500)
        status[v].append(f)
        if sum(map(len,status.values()))%20==0:
            print("progress",d,{k:len(v) for k,v in status.items()},flush=True)
    print("d",d,dict(status),flush=True)
```
