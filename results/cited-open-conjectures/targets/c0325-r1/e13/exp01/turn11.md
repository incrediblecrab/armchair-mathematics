```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import ctypes as C
from ctypes.util import find_library
import numpy as np

# Reconstruct the eight survivors without relying on state from the failed run.
V = np.array([[int(h < i) for h in range(5)] for i in range(6)], dtype=np.int16)
H = np.ones(5, dtype=np.int16)
Z = 0*H
M2 = list(combinations_with_replacement(range(5), 2))
M3 = list(combinations_with_replacement(range(5), 3))
ix2 = np.array([[M2.index(tuple(sorted((i,j)))) for j in range(5)] for i in range(5)])
ix3 = np.array([[M3.index(tuple(sorted((i,)+u))) for u in M2] for i in range(5)])
def mul(a,b):
    v = np.zeros(15, dtype=np.int16)
    np.add.at(v, ix2.ravel(), (a[:,None]*b).ravel())
    return v

pts = [(s,i,a) for s in range(2) for i in range(1,6) for a in range(6) if a != i]
he = [(V[a]-V[i] if not s else Z, V[a]-V[i] if s else Z) for s,i,a in pts]
ca, cb, labels = [], [], []
def eq(U,W,k,l,d):
    ca.append(U); cb.append(W); labels.append((k,l,d))
    return len(ca)-1
def lin(U,W,k,l,d):
    return eq(mul(U,H),mul(W,H),k,l,d)

guards = [[] for _ in pts]
seeds = {}
for k,(s,i,a) in enumerate(pts):
    A,B = he[k]
    for d in range(6):
        w = V[a]-V[d]
        guards[k].append(lin(A-w if s else A, B if s else B-w, k,-1,d))
for k,l in combinations(range(len(pts)),2):
    s,i,a = pts[k]; u,j,b = pts[l]
    if (s,i) == (u,j): continue
    dx = V[a]-V[b]
    A,B = (he[k][h]-he[l][h] for h in (0,1))
    if a == b:
        eq(mul(Z,Z),mul(Z,Z),k,l,a)
        continue
    lin(A,B,k,l,6)
    if s == u:
        lin(A if not s else A-dx, B-dx if not s else B, k,l,8-s)
        sg = 1 if a>b else -1
        seeds[k,l] = s,sg*(A if not s else B),sg*dx
    for d in set(range(6))-{a,b,i,j}:
        U,W = V[b]-V[d],V[a]-V[d]
        eq(mul(he[k][0],U)-mul(he[l][0],W),
           mul(he[k][1],U)-mul(he[l][1],W),k,l,d)

ca,cb = map(np.array,(ca,cb))
K,L,D = np.array(labels,dtype=np.int32).T
G = np.array(guards)
def matrix(lo,hi):
    ident = (lo==0)&(hi==0)
    good = ~ident[G].any(axis=1)
    w = (L>=0)&(ident|((lo<0)&(hi>0)))&good[K]&good[np.maximum(L,0)]
    m = np.zeros((len(pts),len(pts)),dtype=np.uint16)
    np.bitwise_or.at(m,(K[w],L[w]),(1<<D[w]).astype(np.uint16))
    return m|m.T
def lift(c):
    ans = np.zeros((5,len(c),35),dtype=np.int16)
    for h in range(5): ans[h][:,ix3[h]] = c
    return ans
AC,BC = map(lift,(ca,cb))
MC = matrix(np.minimum(ca.min(1),(ca+cb).min(1)),np.maximum(ca.max(1),(ca+cb).max(1)))
seedmat = {}
for (k,l),(s,n,den) in seeds.items():
    if n.max()<=0 or (n-den if s else den-n).max()<=0: continue
    F0,F1 = (BC,AC) if s else (AC,BC)
    T = sum(int(den[h])*F0[h]+int(n[h])*F1[h] for h in range(5))
    m = matrix(T.min(1),T.max(1))
    if m[k,l] & (1<<(8-s)): seedmat[k,l] = m

def bits(n):
    n = int(n)
    while n:
        b = n & -n; n -= b
        yield b.bit_length()-1
adj = [sum(1<<int(l) for l in np.flatnonzero(row)) for row in MC]
pairs = list(combinations(range(10),2))
pi = {e:n for n,e in enumerate(pairs)}
I0,J0 = np.array(pairs).T
tri = [(pi[i,j],pi[i,k],pi[j,k]) for i,j,k in combinations(range(10),3)]
def close(w):
    d = list(map(int,w))
    while True:
        old = tuple(d)
        for e,f,g in tri:
            for a,b,c in ((e,f,g),(f,g,e),(g,e,f)):
                v = d[a]
                if v & (v-1): continue
                if d[b]==v: d[c] &= v
                if d[c]==v: d[b] &= v
                if not d[b]&v: d[c] &= ~v
                if not d[c]&v: d[b] &= ~v
                if not d[b] or not d[c]: return None
        if tuple(d)==old: return old

fixed = [0]*10
counts = [0]*6
live = []
stats = Counter()
def visit(rem):
    if rem:
        j,mask = min(rem,key=lambda z:(z[1].bit_count(),z[0]))
        rest = [(i,u) for i,u in rem if i!=j]
        for k in bits(mask):
            a = pts[k][2]
            if a and counts[a]>=4: continue
            sub = [(i,u&adj[k]) for i,u in rest]
            if not all(u for i,u in sub): continue
            fixed[j]=k; counts[a]+=1; visit(sub); counts[a]-=1
        return
    stats["assignments"] += 1
    q=np.array(fixed); I=q[I0]; J=q[J0]
    common=MC[I,J]; ends=[[],[]]
    for s in (0,1):
        for i,j in combinations(range(5*s,5*s+5),2):
            k,l = sorted((fixed[i],fixed[j]))
            if (k,l) not in seedmat: continue
            w = common & seedmat[k,l][I,J]
            w[pi[i,j]] &= 1<<(8-s)
            if w.all(): ends[s].append(((i,j),w))
    for e,u in ends[0]:
        for f,v in ends[1]:
            w=u&v
            if w.all():
                d=close(w)
                if d: live.append((tuple(pts[k] for k in fixed),e,f,d))
visit([(j,sum(1<<k for k,(s,i,a) in enumerate(pts) if 5*s+i-1==j)) for j in range(10)])
assert stats["assignments"]==4839 and len(live)==8
print("closed branches",len(live),"distinct column assignments",len({q for q,e,f,d in live}),flush=True)

lib=C.CDLL(find_library("z3"))
def sig(name,args,result):
    f=getattr(lib,name); f.argtypes=args; f.restype=result
    return f
ptr=C.c_void_p
mkcfg=sig("Z3_mk_config",[],ptr); delcfg=sig("Z3_del_config",[ptr],None)
mkctx=sig("Z3_mk_context",[ptr],ptr); delctx=sig("Z3_del_context",[ptr],None)
ev=sig("Z3_eval_smtlib2_string",[ptr,C.c_char_p],C.c_char_p)
def decide(text,ms):
    cfg=mkcfg(); ctx=mkctx(cfg); delcfg(cfg)
    try:
        script=f"(set-option :timeout {ms})\n"+text+"\n(check-sat-using qfnra-nlsat)"
        ans=ev(ctx,script.encode()).decode().strip()
        assert ans in ("sat","unsat","unknown"),ans
        return ans
    finally:
        delctx(ctx)

# Decimal SMT-LIB numerals are exact Reals, including constant-only heights.
marks=["0.0","1.0","v2","v3","v4","v5"]
def formula(points,d):
    base=[f"(declare-const {w} Real)" for w in marks[2:]+["m"]]
    base+=["(assert (< 1.0 v2 v3 v4 v5))","(assert (< 0.0 m 1.0))"]
    for k,(s,i,a) in enumerate(points):
        dy=f"(- {marks[a]} {marks[i]})"
        rhs=f"(* m {dy})" if s else dy
        base.append(f"(define-fun y{k} () Real {rhs})")
    terms=[]
    for (k,l),mask in zip(pairs,d):
        a,b=points[k][2],points[l][2]
        if a==b:
            assert mask==1<<a
            continue
        dy=f"(- y{k} y{l})"; dx=f"(- {marks[a]} {marks[b]})"
        cs=tuple(bits(mask))
        expr=[]
        for c in cs:
            if c==6: v=f"(= {dy} 0.0)"
            elif c==7: v=f"(= {dy} {dx})"
            elif c==8: v=f"(= {dy} (* m {dx}))"
            else: v=f"(= (* y{k} (- {marks[b]} {marks[c]})) (* y{l} (- {marks[a]} {marks[c]})))"
            expr.append(v)
        clause=expr[0] if len(expr)==1 else "(or "+" ".join(expr)+")"
        terms.append((k,l,cs,"(assert "+clause+")"))
    return "\n".join(base),terms

assert decide("(define-fun y () Real (- 0.0 1.0))\n(assert (> y 0.0))",1000)=="unsat"
results=Counter()
for points,e,f,d in live:
    base,terms=formula(points,d)
    def check(ts,ms): return decide(base+"\n"+"\n".join(a[-1] for a in ts),ms)
    ts=[a for a in terms if len(a[2])==1]
    ans=check(ts,2000); stage="forced"
    if ans!="unsat":
        ts=terms; ans=check(ts,12000); stage="all clauses"
    results[stage,ans]+=1
    print("columns",tuple(a for s,i,a in points),"seeds",e,f,stage,ans,flush=True)
    if ans=="unsat":
        core=ts[:]
        for a in reversed(ts):
            trial=[z for z in core if z!=a]
            if check(trial,180)=="unsat": core=trial
        assert check(core,3000)=="unsat"
        print("  sufficient pair clauses:",[(k,l,cs) for k,l,cs,_ in core],flush=True)
print("exact branch results",dict(results),flush=True)
```
