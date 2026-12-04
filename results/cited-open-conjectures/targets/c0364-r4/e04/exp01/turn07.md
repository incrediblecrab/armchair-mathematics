```python
import ctypes as C
import ctypes.util
import itertools as it
import math
import time
from collections import Counter, defaultdict
from fractions import Fraction

import numpy as np
import sympy as sp
from scipy.optimize import linprog

start = time.monotonic()
P = [(i,j) for j in range(7) for i in range(7-j)]
idx = {p:k for k,p in enumerate(P)}
inner = [idx[p] for p in P if min(*p,6-sum(p)) > 0]
def rot(p,n):
    i,j = p
    for _ in range(n): i,j = 6-i-j,i
    return i,j
A = []
for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in P:
        vs = [(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(v in idx for v in vs):
            row = np.zeros(28,dtype=np.int32)
            for v,k in zip(vs,(1,1,-1,-1)): row[idx[v]] += k
            A.append(row)
A = np.array(A)
AI = A[:,inner]
G = []
for n,j in it.product(range(3),range(1,6)):
    g = np.zeros(28,dtype=np.int32)
    for t,k in ((j,2),(j-1,-1),(j+1,-1)): g[idx[rot((t,0),n)]]=k
    G.append(g)
G = np.array(G)
pairs = defaultdict(list)
for i,j in it.combinations(range(45),2):
    pairs[tuple(A[i]+A[j])].append((1<<i)|(1<<j))
rules = [(g,math.prod([1])) for g in ()]
rules = [(g, __import__('functools').reduce(int.__or__,g))
         for g in pairs.values() if len(g)>1]
initial = [__import__('functools').reduce(int.__or__,pairs[tuple(g)]) for g in G]
def forced(m):
    F=0
    for i,z in enumerate(initial):
        if not (m>>i&1): F |= z
    while True:
        old=F
        for g,union in rules:
            if F&union!=union and any(F&z==z for z in g): F |= union
        if F==old: return [j for j in range(45) if F>>j&1]
def rank5(rows):
    # A nonzero minor mod 101 certifies the same rank lower bound over Q.
    piv={}
    for v in rows:
        v=v.copy()%101
        for i in sorted(piv):
            if v[i]: v=(v-v[i]*piv[i])%101
        nz=np.flatnonzero(v)
        if len(nz):
            j=int(nz[0]); piv[j]=v*pow(int(v[j]),-1,101)%101
            if len(piv)==5: break
    return len(piv)
def rev(m): return int(f"{m:05b}"[::-1],2)
def expected(f):
    loss=0
    for m in f:
        run=0
        for i in range(5):
            run=0 if m>>i&1 else run+1
            loss+=run
    return 10-loss
def geo(f):
    m=f[0]+32*f[1]+1024*f[2]
    F=forced(m)
    if rank5(AI[F])>=5: return None
    T=sp.Matrix(AI[F].tolist()) if F else sp.zeros(0,10)
    E=np.array([[int(v*math.lcm(*(int(t.q) for t in col))) for v in col]
                for col in T.nullspace()],dtype=np.int32).T
    return F,AI@E,m

# Audit *every* canonical mask, including those omitted by the proposed
# dimension formula. No dimension formula is used for this rejection.
hi={}; total=0
for f in it.combinations_with_replacement(range(32),3):
    if f>tuple(sorted(map(rev,f))): continue
    total+=1
    r=geo(f)
    if r is not None: hi[f]=r
print("all mask orbits, rank>=5 excluded, remaining by (predicted, exact nullity):",
      total,total-len(hi),dict(Counter((expected(f),B.shape[1]) for f,(F,B,m) in hi.items())),flush=True)

# Exhibit an integral lift attaining this nullity. Floating LP only proposes
# the point; every asserted equality/inequality is checked in integer arithmetic.
# For any other strictly Horn-interior boundary on that mask, the same strict
# nonconstant slacks are attainable by convex interpolation with this lift.
good=Counter(); failures=[]; largest=0
for f,(F,B,m) in hi.items():
    al=np.any(B!=0,axis=1).astype(int)
    target=np.array([(m>>j)&1 for j in range(15)],dtype=int)
    test=np.vstack((A,G)); rhs=np.r_[al,target]
    eq=np.vstack((A[F],G[target==0],np.eye(28,dtype=int)[[idx[p] for p in ((0,0),(1,0),(0,1))]]))
    lp=linprog(np.zeros(28),A_ub=-test,b_ub=-rhs,A_eq=eq,b_eq=np.zeros(len(eq)),
               bounds=(None,None),method="highs")
    if not lp.success:
        failures.append((f,"no lift found")); continue
    hh=[Fraction(float(x)).limit_denominator(10000) for x in lp.x]
    den=math.lcm(*(x.denominator for x in hh))
    h=np.array([int(x*den) for x in hh],dtype=object)
    assert np.all(eq@h==0) and np.all(test@h>=rhs*den)
    good[B.shape[1]]+=1; largest=max(largest,max(map(abs,h)))
print("integer-verified maximal-dimension lifts:",dict(good),"failed",failures,
      "largest absolute hive entry",largest,flush=True)

Z=C.CDLL(ctypes.util.find_library("z3"))
def fn(n,ret,*args):
    v=getattr(Z,"Z3_"+n); v.restype=ret; v.argtypes=args; return v
ptr=C.c_void_p
cfg=fn("mk_config",ptr); dc=fn("del_config",None,ptr)
ctx=fn("mk_context",ptr,ptr); dx=fn("del_context",None,ptr)
ev=fn("eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
def solve(q,ms):
    c=cfg(); x=ctx(c); dc(c)
    try: return ev(x,(f"(set-option :timeout {ms})\n"+"\n".join(q)+"\n(check-sat)").encode()).decode().strip()
    finally: dx(x)
def lin(row,p):
    ss=[f"{p}{i}" if k==1 else f"(- {p}{i})" if k==-1 else f"(* {int(k)} {p}{i})"
        for i,k in enumerate(row) if k]
    return "0" if not ss else ss[0] if len(ss)==1 else "(+ "+" ".join(ss)+")"
from functools import lru_cache
@lru_cache(None)
def ternary(d):
    v=np.array(list(it.product((-1,0,1),repeat=d)),dtype=np.int16)
    return v[len(v)//2+1:]
def audit(f,ms):
    F,B,m=hi[f]; d=B.shape[1]
    q=[f"(declare-const h{i} Real)" for i in range(28)]+[f"(declare-const u{i} Real)" for i in range(d)]
    for p in ((0,0),(1,0),(0,1)): q.append(f"(assert (= h{idx[p]} 0))")
    for j,(a,b) in enumerate(zip(A,B)):
        q += [f"(define-fun s{j} () Real {lin(a,'h')})",f"(assert (>= s{j} 0))"]
        if b.any(): q.append(f"(assert (or (>= s{j} 1) (>= {lin(b,'u')} 1)))")
    for j,g in enumerate(G):
        q.append(f"(assert (>= {lin(g,'h')} 1))" if m>>j&1 else f"(assert (= {lin(g,'h')} 0))")
    V=ternary(d)@B.T.astype(np.int16)
    pp=[]; limits=[]
    for sign in (-1,1):
        loss=np.maximum(-sign*V,0)
        cost=loss.sum(axis=1)
        # Include all ties, with a sign-independent direction ordering.
        cut=int(np.partition(cost,min(449,len(cost)-1))[min(449,len(cost)-1)])
        short=int(np.partition(cost,min(99,len(cost)-1))[min(99,len(cost)-1)])
        limits.append((cut,short))
        for i in np.flatnonzero(cost<=cut):
            js=np.flatnonzero(loss[i])
            assert len(js)
            for scale in ((1,2,3) if sign>0 and cost[i]<=short else (1,)):
                ts=[f"(<= s{j} {int(loss[i,j])*scale-1})" for j in js]
                block=ts[0] if len(ts)==1 else "(or "+" ".join(ts)+")"
                if sign>0:
                    p=f"p{len(pp)}"; pp.append(p); q.append(f"(declare-const {p} Bool)")
                    block=f"(or {p} {block})"
                q.append(f"(assert {block})")
    q.append("(assert ((_ at-most 2) "+" ".join(pp)+"))")
    return solve(q,ms),limits
last=(27,31,31)
status=defaultdict(Counter); notproved=[]; maxcost=Counter()
for f in [last]+[f for f in hi if f!=last]:
    if time.monotonic()-start>267: break
    d=hi[f][1].shape[1]
    v,lim=audit(f,14000 if f==last else 1900)
    status[d][v]+=1
    if v!="unsat": notproved.append((f,v))
    maxcost[d]=max(maxcost[d],*(c for c,s in lim))
    if f==last: print("last d=9 face independent replay:",v,"cost cutoffs",lim,flush=True)
print("independent rational replay",{k:dict(v) for k,v in sorted(status.items())},
      "non-UNSAT",notproved,"maximum unit-move costs",dict(maxcost),
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
