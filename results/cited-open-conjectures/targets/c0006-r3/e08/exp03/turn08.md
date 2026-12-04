```python
from itertools import permutations, product, groupby
from collections import Counter
import ctypes as C
from ctypes.util import find_library
from time import monotonic
import re

lib = C.CDLL(find_library("z3"))
def bind(n,r,*args):
    f=getattr(lib,n)
    f.restype,f.argtypes=r,list(args)
    return f
ptr,txt=C.c_void_p,C.c_char_p
cfg=bind("Z3_mk_config",ptr)()
mk=bind("Z3_mk_context",ptr,ptr)
ev=bind("Z3_eval_smtlib2_string",txt,ptr,txt)
dc=bind("Z3_del_context",None,ptr)
def ask(c,s):
    return ev(c,s.encode()).decode().strip()
def model(c,names):
    raw=ask(c,"(get-value ("+" ".join(names)+"))")
    d={k:int(v) for k,v in re.findall(r"\((\w+)\s+(\d+)\)",raw)}
    assert set(d)==set(names),raw
    return [d[n] for n in names]
def OR(xs):
    xs=list(xs)
    return "(or "+" ".join(xs)+")" if xs else "false"
def SUM(xs):
    xs=list(xs)
    return "(+ "+" ".join(xs)+")" if xs else "0"
def blue(a,b):
    return (a-b)%5 in (0,1,4)

perms=list(permutations(range(5)))
first=sorted({min(tuple(s*(x-P[0])%5 for x in P) for s in (-1,1)) for P in perms})
def immediate(A,B):
    for i in range(5):
        e=(i,(i+1)%5)
        last=next(x for x in B[::-1] if x in e)
        for x in A:
            if x in e: break
            if blue(x,last): return True
    return False

def base(W):
    n=len(W)
    names=["t"]+[f"h{i}" for i in range(n)]
    ls=["(set-logic QF_LIA)"]+[f"(declare-const {x} Int)" for x in names]
    def define(x,f):
        ls.append(f"(define-fun {x} () Int {f})")
        return x
    def req(f): ls.append(f"(assert {f})")
    for h in names[1:]: req(f"(>= {h} 1)")
    for x in range(5):
        tot=SUM(f"h{r}" for r in range(n) if W[r]==x)
        req(f"(= t {tot})")
    for x in range(5):
        J=[r for r,y in enumerate(W) if y in (x,(x+1)%5)]
        D=["0"]
        for j,r in enumerate(J):
            D.append(define(f"d{x}_{j}",f"(+ {D[-1]} h{r})"))
        seen=set()
        for r,y in enumerate(W):
            if r in J or not any(blue(y,W[z]) for z in J): continue
            k=sum(j<r for j in J)
            if (k,y) in seen: continue
            seen.add((k,y))
            if k==0:
                assert not blue(y,W[J[-1]])
                continue
            s=D[k]
            q=define(f"q{x}_{r}",f"(- (+ t t) {s})")
            l=define(f"l{x}_{r}",f"(- {q} (ite (< {s} t) 1 0))")
            u=define(f"u{x}_{r}",f"(+ {q} (ite (> {s} t) 1 0))")
            req(OR(f"(and (<= {D[j]} {u}) (< {l} {D[j+1]}))"
                   for j,z in enumerate(J) if not blue(y,W[z])))
    return "\n".join(ls),names

def dp_chain(W,h):
    run=[r for r,z in enumerate(h) for _ in range(z)]
    w=[W[r] for r in run]
    n=len(w)
    L=[[1]*n for _ in w]
    R=[[1]*n for _ in w]
    for i in range(n-2,-1,-1):
        for j in range(i+1,n):
            a,b=L[i][j-1],R[i+1][j]
            if blue(w[i],w[j]): a,b=max(a,b+1),max(b,a+1)
            L[i][j],R[i][j]=a,b
    i=max(range(n),key=lambda i:L[i][-1])
    j=n-1
    P=L[i][j]
    walk=[]
    while True:
        if len(walk)%2==0:
            while i<j and L[i][j]==L[i][j-1]: j-=1
            walk.append(run[i])
            if i==j: break
            i+=1
        else:
            while i<j and R[i][j]==R[i+1][j]: i+=1
            walk.append(run[j])
            if i==j: break
            j-=1
    assert len(walk)==P
    if P%2==0: walk.pop()
    return [p for p,g in groupby(zip(walk[::2],walk[1::2]))],walk[-1]

# Exact fixed-capacity AP_(2t+1) decision without expanding huge runs.
# Process possible pairs in increasing-low, decreasing-high order. At
# each occupied cell, the previous occupied high must nest and join.
def compressed(W,h,t):
    n=len(W)
    cells=[(a,b) for a in range(n) for b in range(n-1,a-1,-1) if blue(W[a],W[b])]
    X=[f"x{i}" for i in range(len(cells))]
    ls=["(set-logic QF_LIA)","(declare-const tail Int)"]
    ls += [f"(declare-const {x} Int)" for x in X]
    def req(f): ls.append(f"(assert {f})")
    req(f"(and (<= 0 tail) (< tail {n}))")
    last=str(n)
    for j,((a,b),x) in enumerate(zip(cells,X)):
        req(f"(>= {x} 0)")
        join=OR([f"(= {last} {n})"]+
                [f"(= {last} {d})" for d in range(b,n) if blue(W[d],W[a])])
        req(f"(=> (> {x} 0) (and (<= {a} tail) (<= tail {b}) {join}))")
        ls.append(f"(define-fun b{j} () Int (ite (> {x} 0) {b} {last}))")
        last=f"b{j}"
    req(OR(f"(and (= tail {r}) (= {last} {d}))"
           for r in range(n) for d in range(r,n) if blue(W[d],W[r])))
    for r in range(n):
        load=[x for ab,x in zip(cells,X) for z in ab if z==r]
        req(f"(<= {SUM(load+[f'(ite (= tail {r}) 1 0)'])} {h[r]})")
    req(f"(>= {SUM(X)} {t})")
    c=mk(cfg)
    try:
        assert ask(c,"\n".join(ls))==""
        status=ask(c,"(check-sat)")
        if status=="unsat": return None
        assert status=="sat",status
        tail,*amount=model(c,["tail"]+X)
        return [ab for ab,k in zip(cells,amount) if k],tail
    finally:
        dc(c)

# This cut excludes exactly those widths for which the displayed
# odd chain can realize >=t pairs. A diagonal is processed last.
def cut(W,h,t,pairs,tail,serial):
    load=Counter([tail])
    G=[set() for _ in W]
    center=None
    for a,b in pairs:
        assert a<=tail<=b and blue(W[a],W[b])
        load.update((a,b))
        if a==b: center=a
        else:
            G[a].add(b)
            G[b].add(a)
    for (a,b),(u,v) in zip(pairs,pairs[1:]):
        assert a<=u<=v<=b and (a,b)!=(u,v) and blue(W[b],W[u])
    assert pairs and blue(W[pairs[-1][1]],W[tail])
    if any(h[i]<z for i,z in load.items()): return None
    res={i:f"(- h{i} {load[i]})" for i in load}
    val={i:h[i]-load[i] for i in load}
    defs=[]
    def define(f):
        name=f"z{serial}_{len(defs)}"
        defs.append(f"(define-fun {name} () Int {f})")
        return name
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
        G[a].remove(b)
        G[b].remove(a)
    if 2*total+val.get(center,0)<2*t: return None
    total=define(SUM(parts))
    double=f"(+ {total} {total} {res.get(center,'0')})"
    fail=OR([f"(< h{i} {load[i]})" for i in load]+[f"(< {double} (+ t t))"])
    defs.append(f"(assert {fail})")
    return "\n".join(defs)

start=monotonic()
outer=[(A,B) for A,B in product(first,perms) if not immediate(A,B)]
hist=Counter()
largest=None
maxt=exact_calls=0
candidate=None
for A,B in outer:
    for M in perms:
        if monotonic()-start>273 or candidate: break
        W=A+M+B
        script,names=base(W)
        c=mk(cfg)
        try:
            assert ask(c,script)==""
            cuts=0
            while monotonic()-start<273:
                status=ask(c,"(check-sat)")
                if status=="unsat":
                    hist[cuts]+=1
                    if largest is None or cuts>largest[0]: largest=(cuts,A,M,B)
                    break
                assert status=="sat",status
                t,*h=model(c,names)
                maxt=max(t,maxt)
                if t>24:
                    status=ask(c,"(push)(assert (<= t 24))(check-sat)")
                    if status=="sat": t,*h=model(c,names)
                    else: assert status=="unsat",status
                    assert ask(c,"(pop)")==""
                scaled=h if t<=32 else [max(1,(z*32+t//2)//t) for z in h]
                pairs,tail=dp_chain(W,scaled)
                more=cut(W,h,t,pairs,tail,cuts)
                if more is None:
                    exact_calls+=1
                    cert=compressed(W,h,t)
                    if cert is None:
                        candidate=(A,M,B,h,t)
                        break
                    more=cut(W,h,t,*cert,cuts)
                    assert more is not None
                assert ask(c,more)==""
                cuts+=1
        finally:
            dc(c)
    if monotonic()-start>273 or candidate: break
print("unbounded three-layer search: endpoint exclusions",(1440-len(outer))*120,
      "other exclusions by symbolic cut count",sorted(hist.items()),
      "unclassified",len(outer)*120-sum(hist.values())-int(candidate is not None))
print("largest",largest,"largest unbounded model t",maxt,
      "exact compressed calls",exact_calls,"candidate",candidate,
      "seconds",round(monotonic()-start,2))
bind("Z3_del_config",None,ptr)(cfg)
```
