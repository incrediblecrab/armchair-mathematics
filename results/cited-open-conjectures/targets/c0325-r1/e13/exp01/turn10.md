```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import ctypes as C
from ctypes.util import find_library
import numpy as np

# Rebuild the only surviving cell: p is the leftmost baseline mark,
# and the two nonhorizontal red directions have slopes 1 and 0<m<1.
V=np.array([[int(h<i) for h in range(5)] for i in range(6)],dtype=np.int16)
H=np.ones(5,dtype=np.int16); Z=0*H
M2=list(combinations_with_replacement(range(5),2))
M3=list(combinations_with_replacement(range(5),3))
ix2=np.array([[M2.index(tuple(sorted((i,j)))) for j in range(5)] for i in range(5)])
ix3=np.array([[M3.index(tuple(sorted((i,)+u))) for u in M2] for i in range(5)])
def mul(a,b):
    v=np.zeros(15,dtype=np.int16)
    np.add.at(v,ix2.ravel(),(a[:,None]*b).ravel())
    return v
pts=[(s,i,a) for s in range(2) for i in range(1,6) for a in range(6) if a!=i]
P=len(pts)
he=[(V[a]-V[i] if not s else Z,V[a]-V[i] if s else Z) for s,i,a in pts]
ca=[]; cb=[]; labels=[]
def eq(U,W,k,l,d):
    ca.append(U); cb.append(W); labels.append((k,l,d))
    return len(ca)-1
def lin(U,W,k,l,d): return eq(mul(U,H),mul(W,H),k,l,d)
guards=[[] for _ in pts]; seeds={}
for k,(s,i,a) in enumerate(pts):
    A,B=he[k]
    for d in range(6):
        w=V[a]-V[d]
        guards[k].append(lin(A-w if s else A,B if s else B-w,k,-1,d))
for k,l in combinations(range(P),2):
    s,i,a=pts[k]; u,j,b=pts[l]
    if (s,i)==(u,j): continue
    dx=V[a]-V[b]; A=he[k][0]-he[l][0]; B=he[k][1]-he[l][1]
    if a==b:
        eq(mul(Z,Z),mul(Z,Z),k,l,a); continue
    lin(A,B,k,l,6)
    if s==u:
        row=lin(A if not s else A-dx,B-dx if not s else B,k,l,8-s)
        sg=1 if a>b else -1
        seeds[k,l]=(s,sg*(A if not s else B),sg*dx)
    for d in range(6):
        if d in (a,b,i,j): continue
        U=V[b]-V[d]; W=V[a]-V[d]
        eq(mul(he[k][0],U)-mul(he[l][0],W),
           mul(he[k][1],U)-mul(he[l][1],W),k,l,d)
ca=np.array(ca); cb=np.array(cb)
K,L,D=np.array(labels,dtype=np.int32).T
G=np.array(guards)
def matrix(lo,hi):
    ident=(lo==0)&(hi==0)
    good=~ident[G].any(axis=1)
    w=(L>=0)&(ident|((lo<0)&(hi>0)))&good[K]&good[np.maximum(L,0)]
    M=np.zeros((P,P),dtype=np.uint16)
    np.bitwise_or.at(M,(K[w],L[w]),(1<<D[w]).astype(np.uint16))
    return M|M.T
def lift(C):
    ans=np.zeros((5,len(C),35),dtype=np.int16)
    for h in range(5): ans[h][:,ix3[h]]=C
    return ans
AC=lift(ca); BC=lift(cb)
MC=matrix(np.minimum(ca.min(1),(ca+cb).min(1)),np.maximum(ca.max(1),(ca+cb).max(1)))
seedmat={}
for (k,l),(s,N,den) in seeds.items():
    if N.max()<=0 or (N-den if s else den-N).max()<=0: continue
    F0,F1=(BC,AC) if s else (AC,BC)
    T=sum(int(den[h])*F0[h]+int(N[h])*F1[h] for h in range(5))
    M=matrix(T.min(1),T.max(1))
    if M[k,l]&(1<<(8-s)): seedmat[k,l]=M
def bits(n):
    n=int(n)
    while n:
        b=n&-n; n-=b; yield b.bit_length()-1
adj=[sum(1<<int(l) for l in np.flatnonzero(row)) for row in MC]
pairs=list(combinations(range(10),2))
pi={e:n for n,e in enumerate(pairs)}
I0,J0=np.array(pairs).T
tri=[(pi[i,j],pi[i,k],pi[j,k]) for i,j,k in combinations(range(10),3)]
def close(dom):
    dom=list(map(int,dom))
    while True:
        old=tuple(dom)
        for e,f,g in tri:
            for a,b,c in ((e,f,g),(f,g,e),(g,e,f)):
                w=dom[a]
                if w&(w-1): continue
                if dom[b]==w: dom[c]&=w
                if dom[c]==w: dom[b]&=w
                if not dom[b]&w: dom[c]&=~w
                if not dom[c]&w: dom[b]&=~w
                if not dom[b] or not dom[c]: return
        if tuple(dom)==old: return old
fixed=[0]*10; counts=[0]*6; live=[]; stats=Counter()
def visit(rem):
    if rem:
        j,mask=min(rem,key=lambda z:(z[1].bit_count(),z[0]))
        rest=[v for v in rem if v[0]!=j]
        for k in bits(mask):
            a=pts[k][2]
            if a and counts[a]>=4: continue
            sub=[(i,u&adj[k]) for i,u in rest]
            if not all(u for i,u in sub): continue
            fixed[j]=k; counts[a]+=1; visit(sub); counts[a]-=1
        return
    stats["assignments"]+=1
    q=np.array(fixed); I=q[I0]; J=q[J0]; common=MC[I,J]
    ends=[[],[]]
    for s in (0,1):
        for i,j in combinations(range(5*s,5*s+5),2):
            k,l=sorted((fixed[i],fixed[j]))
            if (k,l) not in seedmat: continue
            w=common&seedmat[k,l][I,J]
            w[pi[i,j]]&=1<<(8-s)
            if w.all(): ends[s].append(((i,j),w))
    for e,u in ends[0]:
        for f,v in ends[1]:
            w=u&v
            if w.all():
                d=close(w)
                if d: live.append((tuple(pts[k] for k in fixed),e,f,d))
visit([(j,sum(1<<k for k,(s,i,a) in enumerate(pts) if 5*s+i-1==j)) for j in range(10)])
print("cell assignments",stats["assignments"],"closed seed pairs",len(live),flush=True)
assert stats["assignments"]==4839 and len(live)==8

# Exact real arithmetic, independent of polynomial coefficient signs.
# First test just forced, nonvertical pair incidences. Use all disjunctions
# only if necessary. No extra guards are needed to certify infeasibility.
lib=C.CDLL(find_library("z3"))
def sig(name,args,result):
    f=getattr(lib,name); f.argtypes=args; f.restype=result; return f
ptr=C.c_void_p
mkcfg=sig("Z3_mk_config",[],ptr); delcfg=sig("Z3_del_config",[ptr],None)
mkctx=sig("Z3_mk_context",[ptr],ptr); delctx=sig("Z3_del_context",[ptr],None)
ev=sig("Z3_eval_smtlib2_string",[ptr,C.c_char_p],C.c_char_p)
def decide(text,ms):
    cfg=mkcfg(); ctx=mkctx(cfg); delcfg(cfg)
    try:
        script=f"(set-option :timeout {ms})\n"+text+"\n(check-sat-using qfnra-nlsat)"
        return ev(ctx,script.encode()).decode().strip()
    finally: delctx(ctx)
def clause(args):
    return args[0] if len(args)==1 else "(or "+" ".join(args)+")"
def formula(points,d):
    # v0=0 and v1=1 lose no realizations by translation and positive scaling.
    marks=["0","1","v2","v3","v4","v5"]
    base=[f"(declare-const {w} Real)" for w in marks[2:]+["m"]]
    base+=["(assert (< 1 v2 v3 v4 v5))","(assert (< 0 m 1))"]
    for k,(s,i,a) in enumerate(points):
        dy=f"(- {marks[a]} {marks[i]})"
        base.append(f"(define-fun y{k} () Real "+(f"(* m {dy})" if s else dy)+")")
    terms=[]
    for (k,l),mask in zip(pairs,d):
        a,b=points[k][2],points[l][2]
        if a==b:
            assert mask==1<<a
            continue
        ys=f"(- y{k} y{l})"; dx=f"(- {marks[a]} {marks[b]})"
        equations=[]
        for c in bits(mask):
            if c==6: f=f"(= {ys} 0)"
            elif c==7: f=f"(= {ys} {dx})"
            elif c==8: f=f"(= {ys} (* m {dx}))"
            else: f=f"(= (* y{k} (- {marks[b]} {marks[c]})) (* y{l} (- {marks[a]} {marks[c]})))"
            equations.append(f)
        terms.append((mask.bit_count(),k,l,tuple(bits(mask)),"(assert "+clause(equations)+")"))
    return "\n".join(base),sorted(terms)
out=Counter()
for points,e,f,d in live:
    base,terms=formula(points,d)
    forced=[a for a in terms if a[0]==1]
    def check(T,ms): return decide(base+"\n"+"\n".join(a[-1] for a in T),ms)
    ans=check(forced,1500)
    stage="forced"
    if ans!="unsat":
        ans=check(terms,11000); stage="all clauses"
    print("columns",tuple(a for s,i,a in points),"seeds",e,f,stage,ans,flush=True)
    out[stage,ans]+=1
    if ans=="unsat":
        core=list(forced if stage=="forced" else terms)
        # Keep a small, reproducible list of equations/disjunctions.
        for term in reversed(core.copy()):
            trial=[z for z in core if z!=term]
            if check(trial,150)=="unsat": core=trial
        print("  sufficient pair clauses (endpoints, allowed centers)",
              [(k,l,Cs) for n,k,l,Cs,_ in core],flush=True)
print("exact solver results",dict(out))
```
