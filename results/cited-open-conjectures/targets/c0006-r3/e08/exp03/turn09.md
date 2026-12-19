```python
from itertools import permutations, product, groupby
from collections import Counter
import ctypes as C
from ctypes.util import find_library
from time import monotonic
import re
import numpy as np

# Test necessary conditions on a MINIMAL-layer counterexample, without
# specifying the number, order, or positive widths of its interior layers.
lib=C.CDLL(find_library("z3"))
def bind(n,r,*a):
    f=getattr(lib,n)
    f.restype,f.argtypes=r,list(a)
    return f
ptr,txt=C.c_void_p,C.c_char_p
cfg=bind("Z3_mk_config",ptr)()
mk=bind("Z3_mk_context",ptr,ptr)
ev=bind("Z3_eval_smtlib2_string",txt,ptr,txt)
dc=bind("Z3_del_context",None,ptr)
def ask(c,s): return ev(c,s.encode()).decode().strip()
def model(c,names):
    raw=ask(c,"(get-value ("+" ".join(names)+"))")
    vals={k:int(v) for k,v in re.findall(r"\((\w+)\s+(\d+)\)",raw)}
    return [vals[k] for k in names]
def SUM(s):
    s=list(s)
    return "(+ "+" ".join(s)+")" if len(s)>1 else s[0] if s else "0"
def OR(s):
    s=list(s)
    return "(or "+" ".join(s)+")" if s else "false"
def blue(a,b): return (a-b)%5 in (0,1,4)
perms=list(permutations(range(5)))
first=sorted({min(tuple(s*(x-P[0])%5 for x in P) for s in (-1,1)) for P in perms})
def endpoint(A,B):
    for i in range(5):
        e=(i,(i+1)%5)
        y=next(x for x in B[::-1] if x in e)
        for x in A:
            if x in e: break
            if blue(x,y): return True
    return False

# Each middle clique of adjacent types is a single blue run. Keep an
# edge from it to an outer run only if BOTH clique types are compatible.
# Its capacity 2t-d_i-d_(i+1) is exact regardless of the middle order.
def graph(A,B,e,shell=False):
    W=A+(-1,)+B
    E=np.zeros((11,11),bool)
    for r,x in enumerate(W):
        for j,y in enumerate(W):
            if shell:
                E[r,j]=(r<5<j or j<5<r) and blue(x,y)
                if r==5 and j>5: E[r,j]=blue(e,y)
                if j==5 and r>5: E[r,j]=blue(x,e)
            elif r==j==5: E[r,j]=True
            elif r==5 or j==5: E[r,j]=(y if r==5 else x) in (e,(e+1)%5)
            else: E[r,j]=blue(x,y)
    return E

# In shell mode the center singleton is a mandatory final low. In
# ordinary mode take the longest odd prefix of a longest low-start AP.
def walk(E,h,shell):
    run=np.repeat(np.arange(11),h)
    n=len(run)
    impossible=-10000
    L=np.full((n,n),impossible,dtype=np.int32)
    R=L.copy()
    diag=np.arange(n)
    L[diag,diag]=R[diag,diag]=np.where((run==5) | (not shell),1,impossible)
    for d in range(1,n):
        i=diag[:-d]
        j=i+d
        a,b=L[i,j-1],R[i+1,j]
        ok=E[run[i],run[j]]
        L[i,j]=np.maximum(a,np.where(ok & (b>0),1+b,impossible))
        R[i,j]=np.maximum(b,np.where(ok & (a>0),1+a,impossible))
    i=int(np.argmax(L[:,-1]))
    j=n-1
    P=int(L[i,j])
    v=[]
    while True:
        if len(v)%2==0:
            while i<j and L[i,j]==L[i,j-1]: j-=1
            v.append(int(run[i]))
            if i==j: break
            i+=1
        else:
            while i<j and R[i,j]==R[i+1,j]: i+=1
            v.append(int(run[j]))
            if i==j: break
            j-=1
    assert len(v)==P
    if shell:
        assert P%2 and v[-1]==5
    elif P%2==0: v.pop()
    return [p for p,g in groupby(zip(v[::2],v[1::2]))],v[-1],P

# Exact lower bound for this chain at SYMBOLIC capacities. The
# leaf allocation suffices as a constructive certificate even without
# appealing to its optimality. A diagonal can use floor(residual/2).
def chain(E,cap,h,pairs,tail,target,threshold,serial,guard=None):
    if not pairs: return None
    load=Counter([tail])
    G=[set() for _ in h]
    center=None
    for a,b in pairs:
        assert a<=tail<=b and E[a,b]
        load.update((a,b))
        if a==b: center=a
        else: G[a].add(b); G[b].add(a)
    assert all(a<=u<=v<=b and E[b,u] for (a,b),(u,v) in zip(pairs,pairs[1:]))
    assert E[pairs[-1][1],tail]
    if any(h[i]<z for i,z in load.items()): return None
    res={i:f"(- {cap[i]} {z})" for i,z in load.items()}
    val={i:h[i]-z for i,z in load.items()}
    defs=[]
    def define(expr):
        k=f"z{serial}_{len(defs)}"
        defs.append(f"(define-fun {k} () Int {expr})")
        return k
    parts=[str(len(pairs))]
    total=len(pairs)
    while any(G):
        a=next(i for i,g in enumerate(G) if len(g)==1 and i!=center)
        b=next(iter(G[a]))
        z=define(f"(ite (<= {res[a]} {res[b]}) {res[a]} {res[b]})")
        parts.append(z)
        take=min(val[a],val[b])
        total+=take
        val[b]-=take
        res[b]=define(f"(- {res[b]} {z})")
        G[a].remove(b); G[b].remove(a)
    extra=val.get(center,0)
    if 2*total+extra<2*threshold: return None
    pairsum=define(SUM(parts))
    double=SUM([pairsum,pairsum,res.get(center,"0")])
    fail=OR([f"(< {cap[i]} {z})" for i,z in load.items()]+[f"(< {double} (+ {target} {target}))"])
    if guard: fail=f"(=> {guard} {fail})"
    defs.append(f"(assert {fail})")
    return "\n".join(defs)

def base(A,B):
    names=["t","f"]+[f"h{i}" for i in range(10)]
    ls=["(set-logic QF_LIA)"]+[f"(declare-const {x} Int)" for x in names]
    ls+=["(assert (and (<= 0 f) (< f 5)))"]
    ls += [f"(assert (>= {x} 1))" for x in names[2:]]
    d="0"
    for x in range(5):
        ls.append(f"(define-fun d{x} () Int (+ h{A.index(x)} h{5+B.index(x)}))")
        ls.append(f"(assert (< d{x} t))")
        ls.append(f"(define-fun m{x} () Int (ite (> d{x} {d}) d{x} {d}))")
        d=f"m{x}"
    for x in range(5):
        ls.append(f"(define-fun g{x} () Int (- (+ t t) d{x} d{(x+1)%5}))")
    return "\n".join(ls),names

start=monotonic()
outer=[p for p in product(first,perms) if not endpoint(*p)]
hist=Counter()
records=[]
for A,B in outer:
    if monotonic()-start>267: break
    script,names=base(A,B)
    c=mk(cfg)
    try:
        assert ask(c,script)==""
        edges=[graph(A,B,e) for e in range(5)]
        shells=[graph(A,B,f,True) for f in range(5)]
        cuts=0
        local=monotonic()
        while monotonic()-start<270 and monotonic()-local<8:
            ans=ask(c,"(check-sat)")
            if ans=="unsat":
                hist["excluded for any nonempty middle"]+=1
                records.append(("excluded",A,B,cuts))
                break
            assert ans=="sat",ans
            t,f,*h=model(c,names)
            if t>20:
                small=ask(c,"(push)(assert (<= t 20))(check-sat)")
                if small=="sat": t,f,*h=model(c,names)
                else: assert small=="unsat"
                assert ask(c,"(pop)")==""
            ds=[h[A.index(i)]+h[5+B.index(i)] for i in range(5)]
            D=max(ds)
            new=[]
            scaled=False
            Ps=[]
            for e in range(5):
                mid=2*t-ds[e]-ds[(e+1)%5]
                hh=h[:5]+[mid]+h[5:]
                cap=names[2:7]+[f"g{e}"]+names[7:]
                factor=max(1,(sum(hh)+189)//190)
                scaled|=factor>1
                v=[max(1,(a+factor//2)//factor) for a in hh]
                pairs,tail,P=walk(edges[e],v,False)
                Ps.append(P)
                more=chain(edges[e],cap,hh,pairs,tail,"t",t,cuts+len(new))
                if more: new.append(more)
            # Trim the middle to t-D copies/type, keeping every middle
            # layer positive: every type has at least one per layer and
            # t-D is at least the number of such layers. Minimality gives
            # AP_(2(t-D)+1). A D-pair outer shell for every first type
            # would extend this to AP_(2t+1); f is a type that must fail.
            hh=h[:5]+[1]+h[5:]
            cap=names[2:7]+["1"]+names[7:]
            factor=max(1,(sum(hh)+189)//190)
            scaled|=factor>1
            v=[max(1,(a+factor//2)//factor) for a in hh]
            pairs,tail,P=walk(shells[f],v,True)
            more=chain(shells[f],cap,hh,pairs,tail,"m4",D,cuts+len(new),f"(= f {f})")
            if more: new.append(more)
            if not new:
                tag="scaled model deferred" if scaled else "both outer tests inconclusive"
                hist[tag]+=1
                records.append((tag,A,B,t,tuple(h),f,tuple(Ps),P//2,D,cuts))
                break
            assert ask(c,"\n".join(new))==""
            cuts+=len(new)
        else:
            hist["time deferral"]+=1
    finally:
        dc(c)
print("minimal positive-layer counterexample boundary screen; immediate exclusions",1440-len(outer),
      "other outcomes",dict(hist),"unvisited",len(outer)-sum(hist.values()),flush=True)
print("excluded additional outer pairs:",[r for r in records if r[0]=="excluded"])
print("first three inconclusive profiles (t, outer caps, f, five robust clique scores, shell pairs, D, cuts):",
      [r for r in records if r[0]=="both outer tests inconclusive"][:3])
print("seconds",round(monotonic()-start,2))
bind("Z3_del_config",None,ptr)(cfg)
```
