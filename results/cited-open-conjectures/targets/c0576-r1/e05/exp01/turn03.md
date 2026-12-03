```python
from itertools import combinations, product, permutations
from math import comb
import ctypes as ct
import ctypes.util
import time

# Self-contained: the runner does not preserve /tmp between turns.
E = 255
def sub(u, g): return (u & g) == u
def pts(g): return [1 << i for i in range(8) if g & (1 << i)]
def masks(k): return [sum(s) for s in combinations(pts(E), k)]
def name(g): return ''.join(str(i+1) for i in range(8) if g >> i & 1)
def C(n, k): return comb(n, k) if n >= k else 0
legs = [17 << i for i in range(4)]
X = legs[0] | legs[2]
Q = [i | j for i,j in combinations(legs,2) if i | j != X]
L = masks(2)
H = sorted(Q + [h for h in masks(3) if not any(sub(h,q) for q in Q)])
inc = {l:[h for h in H if sub(l,h)] for l in L}
edges = {h:[l for l in L if sub(l,h)] for h in H}
reps = []
seen = set()
for h in H:
    if h in seen: continue
    reps.append(h)
    for pi in permutations(range(4)):
        if {pi[0],pi[2]} != {0,2}: continue
        for flip in product(range(2),repeat=4):
            seen.add(sum(1 << (pi[i%4]+4*((i//4)^flip[i%4]))
                         for i in range(8) if h >> i & 1))
assert len(H)==41 and len(reps)==5 and max(map(len,inc.values()))==6

# Exact height-4 shard certificate. Use V-16P and distribute line terms
# over incidences. With f(b)=b^3-16*C2(b), A(b)=16*C2(b)-3b^2,
# replace A*delta by max(A,0)*delta using delta>=0. Then substitute
# delta=12-b-sum_H(c_H-b). This leaves a unary term and plane terms.
def f(b): return b**3 - 16*C(b,3)
def A(b): return max(0,16*C(b,2)-3*b*b)
def unary(b): return -f(b)-16*C(b,2)+(12-b)*A(b)
def local(b,c): return f(b)-A(b)*(c-b)
# Charge one unit per incidence of a binary line to that line instead
# of its plane. Every two lines in a plane have height sum <=c:
# use [their common point,H] or [empty,H] for disjoint lines.
for n in (3,6):
    maxima = []
    for c in range(5):
        best = max(sum(local(b,c)-(b==1) for b in bs)-f(c)
                   for bs in product(range(c+1),repeat=n)
                   if all(x+y<=c for x,y in combinations(bs,2)))
        assert best<=0
        maxima.append(best)
    print("height 4: maximum plane remainder;",n,"edges:",maxima)
U = [unary(b)+(6 if b==1 else 0) for b in range(5)]
assert U == [0,5,16,130,288]
# Height-four edges share no endpoint with any other positive edge.
# Edges of height >=3 form a matching, of weight <=12 by [empty,E].
by_n4 = {}
for n4 in range(5):
    scores = []
    for n3 in range(5-n4):
        if 4*n4+3*n3>12: continue
        spare = 8-2*(n3+n4)
        for n2 in range(C(spare,2)+1):
            for n1 in range(C(8-2*n4,2)-n3-n2+1):
                # If three disjoint height-four edges exhaust the empty-
                # interval weights, a line outside their union has height 0.
                if n4==3 and (n1 or n2): continue
                scores.append(12**3-16*C(11,3)
                              +sum(u*n for u,n in zip(U[1:],(n1,n2,n3,n4))))
    if scores: by_n4[n4]=max(scores)
print("exact upper bounds on V-16P by number of height-four lines:",by_n4)
assert max(by_n4.values())==-48
print("all five tallest-height-4 shards excluded; V>=1 implies P>=4",flush=True)

# Exact rational SMT on the next-to-saturated shards. Compress each
# inside-line block by writing c_H=b_l+e_H. The line interval gives
# sum e_H<=2. All other planes and all outside lines have height <=2
# by packing with T on [T intersect G,E].
lib = ct.CDLL(ctypes.util.find_library("z3"))
def sig(n,rest,*args):
    v=getattr(lib,n); v.restype=rest; v.argtypes=args; return v
ptr=ct.c_void_p
mkcfg=sig("Z3_mk_config",ptr)
delcfg=sig("Z3_del_config",None,ptr)
mkctx=sig("Z3_mk_context",ptr,ptr)
delctx=sig("Z3_del_context",None,ptr)
ev=sig("Z3_eval_smtlib2_string",ct.c_char_p,ptr,ct.c_char_p)
def S(v):
    v=list(map(str,v))
    return '0' if not v else v[0] if len(v)==1 else '(+ '+' '.join(v)+')'
def times(k,x): return f"(* {k} {x})"
def ite(p,x,y=0): return f"(ite {p} {x} {y})"
def isval(x,i): return f"(= {x} {i})"

def search(T,ms):
    text=[]; query=[]
    def var(x):
        text.append(f"(declare-const {x} Real)"); query.append(x); return x
    def ass(x): text.append(f"(assert {x})")
    def ge(x,y): ass(f"(>= {x} {y})")
    def eq(x,y): ass(isval(x,y))
    def dom(x,hi):
        var(x); ass("(or "+" ".join(isval(x,i) for i in range(hi+1))+")")
        return x
    def defin(x,y):
        text.append(f"(define-fun {x} () Real {y})"); query.append(x); return x
    B={l:dom(f"b{l}",10 if sub(l,T) else 2) for l in L}
    hgt={T:'10'}; extra={}
    for h in H:
        if h==T: continue
        u=h&T
        if u in B:
            extra[h]=dom(f"e{h}",2)
            hgt[h]=defin(f"c{h}",S([B[u],extra[h]]))
            ge(10,hgt[h])
        else: hgt[h]=dom(f"c{h}",2)
    ass("(or "+" ".join(f"(>= {B[l]} 2)" for l in L)+")")
    ass("(or "+" ".join(f"(>= {v} 1)" for g,v in (B|hgt).items() if sub(g,X))+")")
    # Direct [empty,H] rational witnesses and [p,H] singleton packing.
    # All unlisted cover intervals have no intermediate demand.
    for h in H:
        z={q:var(f"w{h}_{q}") for q in pts(h)}
        for w in z.values(): ge(w,0)
        eq(S(z.values()),hgt[h])
        for l in edges[h]: ge(S(z[q] for q in pts(l)),B[l])
        for p in pts(h): ge(hgt[h],S(B[l] for l in edges[h] if l&p))
    for u in [0]+pts(E):
        z={q:var(f"r{u}_{q}") for q in pts(E^u)}
        for w in z.values(): ge(w,0)
        wt={q:S([w,B[u|q]]) if u else w for q,w in z.items()}
        eq(S(wt.values()),12)
        for g,v in (hgt if u else B|hgt).items():
            if sub(u,g): ge(S(wt[q] for q in pts(g^u)),v)
        if u&T: ge(2,S(B[u|q] for q in pts(E^T)))
    V=[728]; P=[45]  # 12^3-10^3 and C3(11)-C3(10)
    for h,c in hgt.items():
        if h!=T and h not in extra:
            V.append(ite(isval(c,2),-8,ite(isval(c,1),-1)))
    for l,b in B.items():
        m=len(inc[l])-1
        if sub(l,T):
            es=[extra[h] for h in inc[l] if h!=T]
            ge(2,S(es))
            for i in range(1,11):
                V.append(ite(isval(b,i),-6*i*i))
                if i>=2: P.append(ite(isval(b,i),-C(i,2)))
            for e in es:
                V.append(ite(isval(e,2),S([-8,times(-12,b)]),
                             ite(isval(e,1),S([-1,times(-3,b)]))))
                P.append(ite(isval(e,2),times(-1,b)))
        else:
            d=var(f"d{l}")
            eq(S([d]+[hgt[h] for h in inc[l]]),S([12,times(m,b)]))
            ge(d,0); ge(12,S([d,b]))
            V.append(ite(isval(b,2),S([8*m,times(-12,d)]),
                         ite(isval(b,1),S([m,times(-3,d)]))))
            P.append(ite(isval(b,2),S([1,times(-1,d)])))
    ge(defin("Volume",S(V)),1); ge(-1,defin("SignedEuler",S(P)))
    cfg=mkcfg(); ctx=mkctx(cfg); delcfg(cfg)
    try:
        start=time.monotonic()
        result=ev(ctx,(f"(set-option :timeout {ms})\n"+"\n".join(text)+"\n(check-sat)").encode()).decode().strip()
        print("height 10",name(T),result,round(time.monotonic()-start,2),flush=True)
        if result=="sat":
            print("model (mask indices, bit 0 = element 1):",
                  ev(ctx,("(get-value ("+" ".join(query)+"))").encode()).decode(),flush=True)
        return result
    finally: delctx(ctx)
for T in reps:
    if search(T,12000)=="sat": break
```
