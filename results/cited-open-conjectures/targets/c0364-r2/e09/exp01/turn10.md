```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd
from ctypes.util import find_library
import ctypes as C
import base64, zlib, time

packed=r"""c-jrk!Al!K7>059-VZX8Wd{)&q$YbR9*XWk(#39f=jfpak)VO5$)Iaobj=RIZnkDRGyi(MKl~m_17(5oKt-T3kW!>HDMP9!Wl1?wp5}oTftG<*fwU%VNcW^IX-7?<O`tZAF=To&mW-z^&@NElQ}3wvv=3x0Sx45BbL2dEkFNn|0p|g!LaLD(q&-rL)MFa(Eg)0KG%|y%N9K@ud=JPKat)Isx5yoGk3yl)=nE7Ug+t*{DwGCgkJ6%aC_U61Y5}!`T0u2X8>kklgW5suaT{<KFxQwH%zMloeg!N(E(<Iy77oh~e~G2V(qUz=>ans|Ip_v@1Kr^zz%*zq8jpU1jm5^JHE4UZ7OjWb!R*m@=p4F_W`~`_&cp7pci4L#8UE~ftaxHM$vJ5_Y5COfS;1!|pU?Sx&*^tgYffKyTJWXfACAjgF5g+LSv~Vl$JZO4dA@D=ZpC*k&tG`)kM$GlS6&-_GF&%YxBP6ldFR)DFnS#vmxJSG@Od&A{}^1X2ba&{D2Pv5eDY#cicup@f*5CFoQp{(l0+m^k<=o27hjY}*W#iR7dtVXif^|fdlvax6l+n=#Pyq)b)pKQt`B5#AnSvq8V<+9;d&U4hVh@_=pmACk^C1W+o-;ZuHK{SI=cQFy;ae+j^kMz|Bfd&@y$~_dyw)-$`dIoDIeuwA`feMRLPUAeB2%;)lsz_UECk1_b1iW<mTb@^8P>1)~bj"""
raw=zlib.decompress(base64.b85decode(packed))
patterns=list(zip(*[iter(raw)]*3))
assert len(patterns)==241
P=[(i,j) for i in range(9) for j in range(9-i)]
I=[p for p in P if min(*p,8-sum(p))>0]
V=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
E={}; rh=[]
for p in P:
    ring=[(p[0]+x,p[1]+y) for x,y in V]
    for k,q in enumerate(ring[:3]):
        x,y=ring[k-1],ring[k+1]
        if all(v in P for v in (q,x,y)):
            E[p,q]=E[q,p]=len(rh)
            rh.append((p,q,x,y))
def edges(p): return [E.get((p,(p[0]+x,p[1]+y))) for x,y in V]
paths=[[(t,0) for t in range(9)],[(8-t,t) for t in range(9)],[(0,8-t) for t in range(9)]]
bd=[[tuple(j for j in edges(p) if j is not None) for p in path[1:-1]] for path in paths]
eq=[]
for p in I:
    es=edges(p)
    for k in range(3): eq.append(((es[k],es[(k+1)%6]),(es[(k+3)%6],es[(k+4)%6])))
def forced(pat):
    S={e for m,B in zip(pat,bd) for j,Z in enumerate(B) if not m>>j&1 for e in Z}
    while True:
        n=len(S)
        for a,b in eq:
            if all(j in S for j in a): S.update(b)
            if all(j in S for j in b): S.update(a)
        if len(S)==n: return S
def kernel(S):
    H={p:[int(p==t) for t in I] for p in P}
    def row(r):
        a,b,c,d=map(H.__getitem__,r)
        return tuple(x+y-z-w for x,y,z,w in zip(a,b,c,d))
    for j in sorted(S):
        v=list(row(rh[j]))
        while sum(t!=0 for t in v)>1:
            k=min((i for i,t in enumerate(v) if t),key=lambda i:abs(v[i]))
            for i,t in enumerate(v):
                if i!=k and t:
                    q=t//v[k]
                    if q:
                        v[i]-=q*v[k]
                        for h in H.values(): h[i]-=q*h[k]
        if any(v):
            k=next(i for i,t in enumerate(v) if t)
            for h in H.values(): h.pop(k)
    assert len(H[P[0]])==3
    return tuple(row(r) for r in rh)
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def neg(a): return tuple(-t for t in a)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
Z=(0,0,0); inf=126
def le(a,b): return all(x<=y for x,y in zip(a,b))
@lru_cache(None)
def graver(F):
    rays=set()
    for a,b in combinations(F,2):
        r=cross(a,b); d=gcd(*r)
        if d: rays.add(tuple(t//d for t in r))
    B=[max(max(L),sum(sorted(L,reverse=True)[:3])-1) for i in range(3) for L in [[abs(r[i]) for r in rays]]]
    cand=[]
    for v in product(*(range(-b,b+1) for b in B)):
        if v<=Z or gcd(*v)!=1: continue
        w=tuple(dot(a,v) for a in F)
        cand.append((sum(map(abs,w)),v,w))
    atoms=[]; images=[]
    for _,v,w in sorted(cand):
        if any(all(0<=a<=b if b>=0 else b<=a<=0 for a,b in zip(u,w)) for u in images): continue
        atoms.extend([v,neg(v)]); images.extend([w,neg(w)])
    return tuple(sorted(atoms))
@lru_cache(None)
def can_open(A,u):
    if not A: return True
    if all(cross(A[0],a)==Z for a in A): return all(dot(A[0],a)>0 for a in A)
    opened=set()
    for a in A:
        t=cross(a,u); w=[dot(b,t) for b in A]
        if min(w)>=0 or max(w)<=0: opened.update(i for i,v in enumerate(w) if v)
    return len(opened)==len(A)
@lru_cache(None)
def boxes(F):
    G=graver(tuple(sorted({max(a,neg(a)) for a in F})))
    triples=set()
    for u,v in combinations(G,2):
        a,b,c=sorted([Z,u,v]); triples.add((sub(b,a),sub(c,a)))
    @lru_cache(None)
    def dem(x): return tuple(max(0,-dot(a,x)) for a in F)
    out=[]
    for u,v in sorted(triples):
        t=tuple(map(max,zip(dem(u),dem(v))))
        points={Z,u,v}; ext={add(x,g) for x,g in product(points,G)}-points
        ds={tuple(max(0,a-b) for a,b in zip(dem(x),t)) for x in ext}
        if (0,)*len(F) in ds: continue
        minimal=[]
        for e in sorted(ds,key=sum):
            if not any(le(z,e) for z in minimal): minimal.append(e)
        U=[(inf,)*len(F)]
        for e in sorted(minimal,key=lambda e:(sum(x!=0 for x in e),sum(e),e)):
            new=set()
            for b in U:
                if not le(e,b): new.add(b); continue
                new.update(b[:i]+(x-1,)+b[i+1:] for i,x in enumerate(e) if x)
            U=[]
            for b in sorted(new,key=sum,reverse=True):
                if not any(le(b,c) for c in U): U.append(b)
        common=[i for i,a in enumerate(F) if dot(a,u)==dot(a,v)==0]
        for b in U:
            if can_open(tuple(F[i] for i in common if b[i]==t[i]==0),u):
                out.append((u,v,t,tuple(inf if y==inf else x+y for x,y in zip(t,b))))
    return out

lib=C.CDLL(find_library("z3"))
def bind(name,ret,*args):
    f=getattr(lib,"Z3_"+name); f.restype=ret; f.argtypes=args; return f
ptr=C.c_void_p; string=C.c_char_p
config=bind("mk_config",ptr); delconfig=bind("del_config",None,ptr)
context=bind("mk_context",ptr,ptr); delcontext=bind("del_context",None,ptr)
evaluate=bind("eval_smtlib2_string",string,ptr,string)
def op(name,L,empty):
    L=list(L)
    return empty if not L else L[0] if len(L)==1 else "("+name+" "+" ".join(L)+")"
def plus(L): return op("+",L,"0")
def And(L): return op("and",L,"true")
def Or(L): return op("or",L,"false")
def lin(a):
    return plus(k if v==1 else f"(- {k})" if v==-1 else
                (f"(* {v} {k})" if v>0 else f"(- (* {-v} {k}))")
                for i,v in enumerate(a) if v for k in [f"d{i}"])
def solve(pat,S,R,F,B,integer):
    sort="Int" if integer else "Real"
    xs=[f"x{i}" if i not in S else "0" for i in range(len(rh))]
    groups=[[xs[j] for j,r in enumerate(R) if r==a] for a in F]
    decl=["(set-option :timeout 4000)", "(set-logic "+("QF_LIA" if integer else "QF_LRA")+")"]
    variables=[x for x in xs if x!="0"]+[f"d{i}" for i in range(3)]
    decl.extend(f"(declare-const {x} {sort})" for x in variables)
    cons=[f"(>= {x} 0)" for x in xs if x!="0"]
    for a,b in eq:
        left=plus(xs[i] for i in a if i not in S); right=plus(xs[i] for i in b if i not in S)
        if left!=right: cons.append(f"(= {left} {right})")
    for m,side in zip(pat,bd):
        for k,r in enumerate(side):
            if m>>k&1: cons.append(f"(>= {plus(xs[i] for i in r if i not in S)} 1)")
    for i,(a,g) in enumerate(zip(F,groups)):
        # m_i is the minimum slack of all rows with signed normal a.
        k=f"m{i}"; decl.append(f"(declare-const {k} {sort})")
        cons.extend(f"(<= {k} {x})" for x in g)
        cons.append(Or(f"(= {k} {x})" for x in g))
        # A single direction must open every nonconstant inequality tight
        # at the anchor. An integer direction suffices for the homogeneous
        # strict conditions; only its infinitesimal positive multiple is used.
        if integer: cons.append(f"(or (> {k} 0) (>= {lin(a)} 1))")
        else: cons.append(f"(> (+ {k} {lin(a)}) 0)")
    choices=[]
    for _,_,lo,hi in B:
        terms=[]
        for i,(a,b) in enumerate(zip(lo,hi)):
            if a==b: terms.append(f"(= m{i} {a})")
            else:
                if a: terms.append(f"(>= m{i} {a})")
                if b!=inf: terms.append(f"(<= m{i} {b})")
        choices.append(And(terms))
    cons.append(Or(choices))
    text="\n".join(decl+[f"(assert {a})" for a in cons]+["(check-sat)"])
    cfg=config(); ctx=context(cfg); delconfig(cfg)
    try:
        ans=evaluate(ctx,text.encode()).decode().strip()
        assert ans in ("unsat","sat","unknown"),ans
        val=None
        if ans=="sat" and integer:
            val=evaluate(ctx,("(get-value ("+" ".join(variables)+"))").encode()).decode().strip()
        return ans,val
    finally: delcontext(ctx)

start=time.monotonic(); stats=Counter(); pending=[]; covered=0; sat_examples=[]
for i,p in enumerate(patterns):
    if time.monotonic()-start>253:
        pending.extend(patterns[i:]); break
    S=forced(p); R=kernel(S); F=tuple(sorted(set(R)-{Z})); B=boxes(F)
    ans,_=solve(p,S,R,F,B,False)
    if ans=="unsat": stats["real relaxation unsat"]+=1; covered+=len(B)
    else:
        status,model=solve(p,S,R,F,B,True); stats[ans+" real / "+status+" integer"]+=1
        if status=="unsat": covered+=len(B)
        elif status=="sat":
            sat_examples.append((p,model))
            print("integer witness",p,model,flush=True)
            pending.extend(patterns[i+1:]); break
        else: pending.append(p)
    if (i+1)%50==0: print(i+1,dict(stats),round(time.monotonic()-start,1),flush=True)
print("exact anchor feasibility, no upper size bound:",dict(stats),"excluded boxes",covered)
print("unresolved or unprocessed",len(pending),"integer witnesses",len(sat_examples),"seconds",round(time.monotonic()-start,2))
if pending: print("pending records:",base64.b85encode(zlib.compress(bytes(x for p in pending for x in p),9)).decode())
```
