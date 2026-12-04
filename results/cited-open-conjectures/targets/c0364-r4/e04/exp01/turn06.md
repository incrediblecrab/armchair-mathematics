```python
import ctypes as C
import ctypes.util
import itertools as it
import time
from functools import lru_cache
import numpy as np

# Resolve the sole SAT relaxation, the middle flat on one side at d=9.
P = [(i,j) for j in range(7) for i in range(7-j)]
I = {p:k for k,p in enumerate(P)}
inner = [p for p in P if min(*p,6-sum(p))>0]
A = []
for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in P:
        vs = [(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(v in I for v in vs):
            row = np.zeros(28,dtype=int)
            for v,k in zip(vs,(1,1,-1,-1)): row[I[v]] += k
            A.append(row)
A = np.array(A)
def rot(p,n):
    i,j = p
    for _ in range(n): i,j = 6-i-j,i
    return i,j
G = []
for n,j in it.product(range(3),range(1,6)):
    g = np.zeros(28,dtype=int)
    for t,k in ((j,2),(j-1,-1),(j+1,-1)): g[I[rot((t,0),n)]] = k
    G.append(g)
fixed, = [(i,j) for i,j in it.combinations(range(45),2)
          if np.array_equal(A[i]+A[j],G[2])]
# With the boundary held fixed, the flat equates these two increments.
free = [p for p in inner if p!=(3,1)]
E = np.zeros((28,9),dtype=int)
for p in inner: E[I[p],free.index((2,1) if p==(3,1) else p)] = 1
B = A@E
assert not B[list(fixed)].any() and len(free)==9
print("fixed rhombi, free coordinates:",fixed,free,flush=True)

Z = C.CDLL(ctypes.util.find_library("z3"))
def fn(n,ret,*args):
    v=getattr(Z,"Z3_"+n); v.restype=ret; v.argtypes=args; return v
ptr=C.c_void_p
cfg=fn("mk_config",ptr); dc=fn("del_config",None,ptr)
param=fn("set_param_value",None,ptr,C.c_char_p,C.c_char_p)
ctx=fn("mk_context",ptr,ptr); dx=fn("del_context",None,ptr)
ev=fn("eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
def lin(row,p):
    ss=[f"{p}{i}" if k==1 else f"(- {p}{i})" if k==-1 else f"(* {int(k)} {p}{i})"
        for i,k in enumerate(row) if k]
    return "0" if not ss else ss[0] if len(ss)==1 else "(+ "+" ".join(ss)+")"
def setup(integral):
    q=[f"(declare-const h{i} {'Int' if integral else 'Real'})" for i in range(28)]
    q += [f"(declare-const u{i} Real)" for i in range(9)]
    for p in ((0,0),(1,0),(0,1)): q.append(f"(assert (= h{I[p]} 0))")
    for j,(a,b) in enumerate(zip(A,B)):
        q += [f"(define-fun s{j} () {'Int' if integral else 'Real'} {lin(a,'h')})",
              f"(assert (>= s{j} 0))"]
        if b.any(): q.append(f"(assert (or (>= s{j} 1) (>= {lin(b,'u')} 1)))")
    for j,g in enumerate(G):
        q.append(f"(assert (= {lin(g,'h')} 0))" if j==2 else
                 f"(assert (>= {lin(g,'h')} 1))")
    return q

# Choose a total order on the lattice, then take its least hive. Every
# negative move must fail; at most two distinct positive moves can succeed.
M=np.array(list(it.product((-1,0,1),repeat=9)),dtype=np.int16)
M=M[np.any(M!=0,axis=1)]
V=M@B.T.astype(np.int16)
loss=np.maximum(-V,0)
cost=loss.sum(axis=1); width=(loss>0).sum(axis=1)
def moves(seed,n):
    rng=np.random.default_rng(seed)
    perm=np.arange(9) if seed==0 else rng.permutation(9)
    signs=np.ones(9,dtype=int) if seed==0 else rng.choice([-1,1],9)
    ordM=M[:,perm]*signs
    positive=ordM[np.arange(len(M)),np.argmax(ordM!=0,axis=1)]>0
    out=[]
    for plus in (False,True):
        ids=np.flatnonzero(positive==plus)
        ids=ids[np.lexsort((ids,width[ids],cost[ids]))[:n]]
        for k in ids: out.append((bool(plus),int(k),1))
        if plus:
            for k in ids[:min(n,100)]:
                out.extend([(True,int(k),2),(True,int(k),3)])
    assert len({tuple(M[k]*s) for _,k,s in out})==len(out)
    return out,perm.tolist(),signs.tolist()
@lru_cache(None)
def blocked(k,scale):
    js=np.flatnonzero(loss[k]); assert len(js)
    ss=[f"(<= s{j} {int(loss[k,j])*scale-1})" for j in js]
    return ss[0] if len(ss)==1 else "(or "+" ".join(ss)+")"

def check(mm,integral,ms,core=False):
    q=setup(integral); pp=[]; aa=[]
    for t,(pos,k,s) in enumerate(mm):
        cond=blocked(k,s)
        if pos:
            pp.append(f"p{t}"); q.append(f"(declare-const p{t} Bool)")
            cond=f"(or p{t} {cond})"
        if core:
            aa.append(f"a{t}"); q.append(f"(declare-const a{t} Bool)")
            cond=f"(=> a{t} {cond})"
        q.append(f"(assert {cond})")
    if len(pp)>2: q.append("(assert ((_ at-most 2) "+" ".join(pp)+"))")
    cmd="(check-sat-assuming ("+" ".join(aa)+"))" if core else "(check-sat)"
    c=cfg()
    if core: param(c,b"unsat_core",b"true")
    x=ctx(c); dc(c)
    try:
        v=ev(x,("\n".join([f"(set-option :timeout {ms})"]+q+[cmd])).encode()).decode().strip()
        sub=None
        if core and v=="unsat":
            raw=ev(x,b"(get-unsat-core)").decode().strip()
            if raw.startswith("(") and "error" not in raw:
                sub=[mm[int(a[1:])] for a in raw[1:-1].split()]
        return v,sub
    finally: dx(x)

start=time.monotonic()
for n,seed,integral in [(450,0,False),(900,0,False),(450,1,False),
                        (450,2,False),(1200,1,True),(2200,3,False),
                        (4200,4,True),(9841,0,True)]:
    if time.monotonic()-start>200: break
    mm,perm,signs=moves(seed,n)
    v,_=check(mm,integral,12000)
    print("directions/side, order seed, integral, outcome:",n,seed,integral,v,flush=True)
    if v!="unsat": continue
    cv,sub=check(mm,integral,16000,True)
    cert=sub if cv=="unsat" and sub is not None else mm
    assert check(cert,integral,25000)[0]=="unsat"
    # Shrink the replayable certificate without relying on proof logging.
    for div in (4,8,16,32):
        chunk=max(1,len(cert)//div)
        for k in reversed(range(0,len(cert),chunk)):
            if time.monotonic()-start>235: break
            trial=cert[:k]+cert[k+chunk:]
            if check(trial,integral,700)[0]=="unsat": cert=trial
    v,_=check(cert,integral,22000)
    print("verified certificate:",v,"integral",integral,"order",perm,signs,
          "negative/positive",sum(not p for p,k,s in cert),sum(p for p,k,s in cert),flush=True)
    if len(cert)<=200:
        print("moves as (ternary-vector index after deleting zero, multiplier); sign follows order:",
              [(k,s) for p,k,s in cert])
    break
```
