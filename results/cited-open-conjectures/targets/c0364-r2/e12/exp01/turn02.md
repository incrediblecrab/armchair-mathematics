```python
from itertools import combinations
from functools import cache
from collections import Counter
import ctypes as C
from ctypes.util import find_library
import re
import numpy as np

def rigid(a,b,c):
    if any(x>z for x,z in zip(a,c)):
        return False
    cells=[(i,j) for i in range(len(a)) for j in range(c[i]-1,a[i]-1,-1)]
    tab={}
    used=[0]*len(b)
    def rec(k):
        if k==len(cells):
            return 1
        i,j=cells[k]
        ans=0
        for t in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]):
                continue
            tab[i,j]=t
            used[t]+=1
            ans+=rec(k+1)
            used[t]-=1
            del tab[i,j]
            if ans>=2:
                break
        return ans
    return rec(0)==1

labels=[]
forms=[]
keep=[]
for r in range(1,8):
    ss=list(combinations(range(8),r))
    part={I:tuple((v-i) for i,v in reversed(list(enumerate(I)))) for I in ss}
    bysize={}
    for I in ss:
        bysize.setdefault(sum(part[I]),[]).append(I)
    groups={}
    for I in ss:
        for J in ss:
            for K in bysize.get(sum(part[I])+sum(part[J]),()):
                if not rigid(part[I],part[J],part[K]):
                    continue
                a,b=int(0 in J),sum(v<3 for v in J)
                h=tuple(int(i in I) for i in range(8))+(a,b)+tuple(-int(i in K) for i in range(8))
                key=tuple(sum(h[:t]) for t in range(1,8))+(a,b)+tuple(sum(h[10:10+t]) for t in range(1,8))
                groups.setdefault(key,len(forms))
                forms.append(h)
                labels.append((I,J,K))
    keys=list(groups)
    masks=[]
    for col in zip(*keys):
        eq={}
        for i,v in enumerate(col):
            eq[v]=eq.get(v,0)|(1<<i)
        acc=0
        for v in sorted(eq):
            acc|=eq[v]
            eq[v]=acc
        masks.append(eq)
    for i,k in enumerate(keys):
        d=(1<<len(keys))-1
        for m,v in zip(masks,k):
            d &= m[v]
        if d==1<<i:
            keep.append(groups[k])

F=np.array(forms,dtype=np.int64)
H=F[keep]
S=[]
X=[]
for k,p,q in ((5,2,1),(6,0,2)):
    for s in combinations(range(8),k):
        S.append(s)
        X.append([sum(j>i for j in s) for i in range(8)]+[p,q]+[sum(j>=i for j in s) for i in range(8)])
V=F@np.array(X,dtype=np.int64).T
W=V[keep]
assert F.shape==(8499,18) and H.shape==(1161,18) and V.min()==0

def lr(x):
    l,p,q,n=x[:8],x[8],x[9],x[10:]
    m=(p+q,q,q)
    @cache
    def dp(i,b,c,u,v):
        if i==8:
            return int((b,c)==m[1:])
        d=n[i]-l[i]
        a=sum(n[:i])-sum(l[:i])-b-c
        g=l[i-1]-l[i] if i else d
        if i and d>g+u+v:
            return 0
        ans=0
        for z in range(max(0,d-g-u),1+min(d,q-c,b-c)):
            for y in range(max(0,d-z-g,d-z-(m[0]-a)),1+min(d-z,q-b,a-b)):
                ans+=dp(i+1,b+y,c+z,d-y-z,y)
        return ans
    ans=dp(0,0,0,0,0)
    dp.cache_clear()
    return ans

def certify(x):
    p,q=x[8:10]
    ix=[i for i,a in enumerate(X) if p>=a[8] and q>=a[9]]
    target=F@x
    diff=target[:,None]-V[:,ix]
    assert min(target)>=2 and max(diff.min(axis=0))<0
    print("boundary",x[:8],(p+q,q,q),x[10:],"minimum",min(target),
          "remainder minima",sorted(Counter(map(int,diff.min(axis=0))).items()),flush=True)
    # A short, explicitly indexed cover suffices; minimality is not needed.
    remaining=np.ones(len(ix),dtype=bool)
    while np.any(remaining):
        d=diff[:,remaining]<0
        hits=d.sum(axis=1)
        options=np.flatnonzero(hits==max(hits))
        j=min(options,key=lambda j:(len(labels[j][0]),int(target[j]),labels[j]))
        fresh=remaining & (diff[j]<0)
        print("  one-based I,J,K",tuple(tuple(v+1 for v in L) for L in labels[j]),
              "H(target)",int(target[j]),"newly blocked",int(fresh.sum()),
              "seed margin range on those",(int(V[j,np.array(ix)[fresh]].min()),int(V[j,np.array(ix)[fresh]].max())))
        remaining &= ~fresh
    print("base LR",lr(x),flush=True)

certify([33,28,23,18,17,11,1,0,1,28,43,37,36,31,26,21,16,6])
certify([35,30,25,24,13,12,1,0,2,29,45,39,38,33,28,23,12,11])

names=[f"l{i}" for i in range(8)]+["p","q"]+[f"n{i}" for i in range(8)]
trace=np.array([1]*8+[1,3]+[-1]*8)
def lin(h):
    a=[v if t==1 else f"(- {v})" if t==-1 else f"(* {int(t)} {v})" for t,v in zip(h,names) if t]
    return a[0] if len(a)==1 else "(+ "+" ".join(a)+")"
base=[f"(declare-const {v} Int)" for v in names]+["(assert (= l7 0))","(assert (>= n7 0))",f"(assert (= {lin(trace)} 0))"]
base += [f"(assert (> {v}{i} {v}{i+1}))" for v in "ln" for i in range(7)]
base += [f"(define-fun h{j} () Int {lin(h if sum(h[:8])<=4 else h-trace)})" for j,h in enumerate(H)]
lib=C.CDLL(find_library("z3"))
P,T=C.c_void_p,C.c_char_p
def api(n,out,*args):
    f=getattr(lib,"Z3_"+n)
    f.restype,f.argtypes=out,list(args)
    return f
mkcfg=api("mk_config",P)
setp=api("set_param_value",None,P,T,T)
mkctx=api("mk_context",P,P)
delcfg=api("del_config",None,P)
delctx=api("del_context",None,P)
mk=api("mk_solver",P,P)
inc=api("solver_inc_ref",None,P,P)
load=api("solver_from_string",None,P,P,T)
check=api("solver_check",C.c_int,P,P)
model=api("solver_get_model",P,P,P)
show=api("model_to_string",T,P,P)
def solve(text):
    cfg=mkcfg()
    setp(cfg,b"timeout",b"20000")
    ctx=mkctx(cfg)
    delcfg(cfg)
    try:
        s=mk(ctx)
        inc(ctx,s)
        load(ctx,s,text.encode())
        res=check(ctx,s)
        if res!=1:
            return {-1:"UNSAT",0:"UNKNOWN"}[res],None
        vals=dict(re.findall(r"(?m)^\s*(l[0-7]|n[0-7]|p|q)\s*->\s*(\d+)\s*$",show(ctx,model(ctx,s)).decode()))
        return "SAT",[int(vals[v]) for v in names]
    finally:
        delctx(ctx)

for reg,ix in [("(= p 1)",list(range(56,84))),("(>= p 2)",list(range(84)))]:
    lo=2
    hi=int(W[:,ix].max(axis=0).min())
    assert hi>lo
    unknown=set()
    print("q>=2,",reg,"a priori universal floor",hi,flush=True)
    while True:
        candidates=[m for m in range(lo+1,hi) if m not in unknown]
        if not candidates:
            break
        m=min(candidates,key=lambda v:abs(2*v-lo-hi))
        clauses=set()
        for i in ix:
            atoms=[f"(<= h{j} {W[j,i]-1})" for j in np.flatnonzero(W[:,i]>m)]
            clauses.add("(assert "+("(or "+" ".join(atoms)+")" if atoms else "false")+")")
        text="\n".join(base+[f"(assert (>= h{j} {m}))" for j in range(len(H))]
                       +[f"(assert {reg})","(assert (>= q 2))"]+sorted(clauses,key=lambda t:(len(t),t)))
        status,x=solve(text)
        print("q>=2,",reg,"floor",m,status,flush=True)
        if status=="SAT":
            actual=int((F@x).min())
            assert m<=actual<hi
            certify(x)
            lo=actual
        elif status=="UNSAT":
            hi=m
        else:
            unknown.add(m)
    print("q>=2,",reg,"largest verified failing minimum",lo,"universal from",hi,flush=True)
```
