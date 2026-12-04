```python
from itertools import permutations, product, groupby
from collections import Counter
import ctypes as C
from ctypes.util import find_library
from time import monotonic
import re

lib = C.CDLL(find_library("z3"))
def bind(n, r, *args):
    f = getattr(lib,n)
    f.restype, f.argtypes = r,list(args)
    return f
ptr, txt = C.c_void_p, C.c_char_p
cfg = bind("Z3_mk_config",ptr)()
mk = bind("Z3_mk_context",ptr,ptr)
ev = bind("Z3_eval_smtlib2_string",txt,ptr,txt)
dc = bind("Z3_del_context",None,ptr)
def ask(ctx,s):
    return ev(ctx,s.encode()).decode().strip()

def blue(x,y):
    return (x-y)%5 in (0,1,4)
perms = list(permutations(range(5)))
def canon(P):
    return min(tuple(s*(x-P[0])%5 for x in P) for s in (-1,1))
first = sorted(set(map(canon,perms)))
def immediate(A,B):
    for i in range(5):
        e = (i,(i+1)%5)
        last = next(y for y in B[::-1] if y in e)
        for x in A:
            if x in e:
                break
            if blue(x,last):
                return True
    return False

# Necessary conditions: all five full-clique-plus-one insertions fail.
def base(W):
    n=len(W)
    names=["t"]+["h"+str(i) for i in range(n)]
    ls=["(set-logic QF_LIA)"]+[f"(declare-const {x} Int)" for x in names]
    def define(x,f):
        ls.append(f"(define-fun {x} () Int {f})")
        return x
    def req(f):
        ls.append(f"(assert {f})")
    for h in names[1:]:
        req(f"(>= {h} 1)")
    for x in range(5):
        req("(= t (+ "+" ".join(f"h{r}" for r in range(n) if W[r]==x)+"))")
    for x in range(5):
        J=[r for r in range(n) if W[r] in (x,(x+1)%5)]
        D=["0"]
        for j,r in enumerate(J):
            D.append(define(f"d{x}_{j}",f"(+ {D[-1]} h{r})"))
        seen=set()
        for r,y in enumerate(W):
            if r in J or not any(blue(y,W[j]) for j in J):
                continue
            k=sum(j<r for j in J)
            if (k,y) in seen:
                continue
            seen.add((k,y))
            if k==0:
                assert not blue(y,W[J[-1]])
                continue
            s=D[k]
            q=define(f"q{x}_{r}",f"(- (+ t t) {s})")
            l=define(f"l{x}_{r}",f"(- {q} (ite (< {s} t) 1 0))")
            u=define(f"u{x}_{r}",f"(+ {q} (ite (> {s} t) 1 0))")
            bad=[f"(and (<= {D[j]} {u}) (< {l} {D[j+1]}))"
                 for j,z in enumerate(J) if not blue(y,W[z])]
            req("(or "+" ".join(bad)+")")
    return "\n".join(ls),names

# Recover a longest low-start ordered AP; retain its longest odd prefix.
def longest(W,h):
    run=[r for r,z in enumerate(h) for _ in range(z)]
    w=[W[r] for r in run]
    n=len(w)
    L=[[1]*n for _ in w]
    R=[[1]*n for _ in w]
    for i in range(n-2,-1,-1):
        for j in range(i+1,n):
            a,b=L[i][j-1],R[i+1][j]
            if blue(w[i],w[j]):
                L[i][j],R[i][j]=max(a,1+b),max(b,1+a)
            else:
                L[i][j],R[i][j]=a,b
    i=max(range(n),key=lambda i:L[i][-1])
    j=n-1
    P=L[i][j]
    walk=[]
    low=True
    while True:
        if low:
            while j>i and L[i][j]==L[i][j-1]:
                j-=1
            walk.append(i)
            if i==j:
                break
            i+=1
        else:
            while j>i and R[i][j]==R[i+1][j]:
                i+=1
            walk.append(j)
            if i==j:
                break
            j-=1
        low=not low
    assert len(walk)==P and all(blue(w[a],w[b]) for a,b in zip(walk,walk[1:]))
    v=[run[z] for z in walk[:P if P%2 else P-1]]
    pairs=[p for p,g in groupby(zip(v[::2],v[1::2]))]
    return P,pairs,v[-1]

# Symbolically maximize the multiplicities of one exact run-pair chain.
# Reserve its mandatory pairs and tail. The distinct nonloop pairs
# form a forest: every new pair introduces at least one new endpoint.
# On a leaf edge, using min(residual capacities) is optimal by exchange.
# Process a possible diagonal run last; each extra pair there costs two.
def block_chain(W,h,t,pairs,tail,serial):
    load=Counter([tail])
    G=[set() for _ in W]
    center=None
    for a,b in pairs:
        assert blue(W[a],W[b])
        load.update((a,b))
        if a==b:
            assert center is None
            center=a
        else:
            G[a].add(b)
            G[b].add(a)
    for (_,b),(a,_) in zip(pairs,pairs[1:]):
        assert blue(W[b],W[a])
    assert blue(W[pairs[-1][1]],W[tail])
    used=sorted(load)
    assert all(load[i]<=h[i] for i in used)
    res={i:f"(- h{i} {load[i]})" for i in used}
    value={i:h[i]-load[i] for i in used}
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
        take=min(value[a],value[b])
        total+=take
        value[b]-=take
        res[b]=define(f"(- {res[b]} {z})")
        G[a].remove(b)
        G[b].remove(a)
    val="(+ "+" ".join(parts)+")"
    double=f"(+ {val} {val} {res[center] if center is not None else '0'})"
    assert 2*total+(value[center] if center is not None else 0)>=2*t
    fails=[f"(< h{i} {load[i]})" for i in used]+[f"(< {double} (+ t t))"]
    defs.append("(assert (or "+" ".join(fails)+"))")
    return "\n".join(defs)

start=monotonic()
outer=[(A,B) for A,B in product(first,perms) if not immediate(A,B)]
assert len(outer)==30
hist=Counter()
largest=None
max_t=0
candidate=None
unfinished=[]
for A,B in outer:
    if candidate or monotonic()-start>270:
        break
    for M in perms:
        if monotonic()-start>270:
            break
        W=A+M+B
        script,names=base(W)
        ctx=mk(cfg)
        try:
            assert ask(ctx,script)==""
            cuts=0
            while monotonic()-start<=270:
                status=ask(ctx,"(check-sat)")
                if status=="unsat":
                    hist[cuts]+=1
                    if largest is None or cuts>largest[0]:
                        largest=(cuts,A,M,B)
                    break
                assert status=="sat",status
                raw=ask(ctx,"(get-value ("+" ".join(names)+"))")
                d={k:int(v) for k,v in re.findall(r"\((\w+)\s+(\d+)\)",raw)}
                h=tuple(d[n] for n in names[1:])
                t=d["t"]
                max_t=max(t,max_t)
                if t>250:
                    unfinished.append((A,M,B,cuts,t))
                    break
                P,pairs,tail=longest(W,h)
                assert P>=2*t
                if P==2*t:
                    candidate=(A,M,B,h,t,P)
                    break
                more=block_chain(W,h,t,pairs,tail,cuts)
                assert ask(ctx,more)==""
                cuts+=1
        finally:
            dc(ctx)
        if candidate:
            break
print("Three layers with arbitrary positive run widths and equal type totals:")
print("endpoint-excluded:",(1440-len(outer))*120,
      "remaining templates proved impossible by # symbolic chain cuts:",sorted(hist.items()))
print("largest cut count/template:",largest,"largest model t:",max_t,
      "large-model deferrals:",unfinished[:5],"# deferrals:",len(unfinished))
print("candidate (A,M,B,capacities,t,P):",candidate,
      "templates not classified:",len(outer)*120-sum(hist.values())-int(candidate is not None),
      "seconds:",round(monotonic()-start,2))
bind("Z3_del_config",None,ptr)(cfg)
```
