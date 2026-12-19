```python
from itertools import combinations, combinations_with_replacement, permutations, islice
from functools import cache
from collections import Counter
from math import comb
import ctypes as C, ctypes.util, re, time
import numpy as np

def tabs(a,b,c):
    n=len(c)
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return
    def rows(i,u,prev,T):
        if i==n:
            yield T
            return
        L=c[i]-a[i]
        cap=[b[j]-u[j] for j in range(i+1)]
        for j in range(1,i+1): cap[j]=min(cap[j],u[j-1]-u[j])
        lim=[L]*(i+1)
        if i:
            lim[0]=a[i-1]-a[i]
            for j in range(1,i+1): lim[j]=lim[j-1]+prev[j-1]
        suf=[0]*(i+2)
        for j in reversed(range(i+1)): suf[j]=suf[j+1]+cap[j]
        def fill(j,left,row):
            if j==i+1:
                if not left:
                    v=tuple(x+y for x,y in zip(u,row))+u[i+1:]
                    yield from rows(i+1,v,row,T+(row,))
                return
            for z in range(max(0,left-suf[j+1]),1+min(left,cap[j],lim[j]-L+left)):
                yield from fill(j+1,left-z,row+(z,))
        yield from fill(0,L,())
    yield from rows(0,(0,)*n,(),())

def count(t,cap=None):
    return sum(1 for _ in islice(tabs(*t),cap))
def triple(g):
    a,b,c=(tuple(sum(g[i+j:i+5]) for j in range(6)) for i in (0,5,10))
    s=sum(a)+sum(b)+sum(c)
    assert s%6==0
    return a,b,tuple(s//6-x for x in reversed(c))
def horn():
    H=set()
    for r in range(1,6):
        U=list(combinations(range(6),r))
        p={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in U}
        w={I:tuple(6*sum(x<j for x in I)-r*j for j in range(1,6)) for I in U}
        for I in U:
            for J in U:
                for K in U:
                    if count((p[I],p[J],p[K]),2)==1:
                        H.add(w[I]+w[J]+w[tuple(5-x for x in reversed(K))])
    return np.array(sorted(H),dtype=np.int32)
def orbit(g):
    b=[tuple(g[i:i+5]) for i in (0,5,10)]
    return {sum(p,()) for a in (b,[x[::-1] for x in b]) for p in permutations(a)}

P,I,S=C.c_void_p,C.c_int,C.c_char_p
def bind(lib,name,result,*args):
    f=getattr(lib,name); f.argtypes=args; f.restype=result
    return f
isl=C.CDLL(ctypes.util.find_library("isl"))
def ib(s,r,*args): return bind(isl,"isl_"+s,r,*args)
ic=ib("ctx_alloc",P)()
read=ib("basic_set_read_from_str",P,P,S)
red=ib("basic_set_remove_redundancies",P,P)
getlist=ib("basic_set_get_constraint_list",P,P)
ncon=ib("constraint_list_n_constraint",I,P)
at=ib("constraint_list_get_constraint",P,P,I)
eq=ib("constraint_is_equality",I,P)
co=ib("constraint_get_coefficient_val",P,P,I,I)
num=ib("val_get_num_si",C.c_long,P)
vf=ib("val_free",P,P); cf=ib("constraint_free",P,P)
lf=ib("constraint_list_free",P,P); bf=ib("basic_set_free",P,P)
def facets(A):
    k=A.shape[1]; A=A//np.gcd.reduce(abs(A),axis=1)[:,None]
    def f(h): return " + ".join(f"{a}*x{i}" for i,a in enumerate(h) if a)
    text="{ ["+",".join(f"x{i}" for i in range(k))+"] : "+" and ".join(f(h)+" >= 0" for h in np.unique(A,axis=0))+" }"
    b=red(read(ic,text.encode())); assert b
    L=getlist(b); out=[]
    for i in range(ncon(L)):
        c=at(L,i); assert not eq(c); h=[]
        for j in range(k):
            v=co(c,3,j); h.append(num(v)); vf(v)
        cf(c); out.append(h)
    lf(L); bf(b)
    return np.array(out,dtype=np.int32)

z3=C.CDLL(ctypes.util.find_library("z3"))
def zb(s,r,*args): return bind(z3,"Z3_"+s,r,*args)
cfg=zb("mk_config",P); ctx=zb("mk_context",P,P); delcfg=zb("del_config",None,P)
done=zb("del_context",None,P); ev=zb("eval_smtlib2_string",S,P,S)
def form(h):
    t=[f"x{i}" if a==1 else f"(- x{i})" if a==-1 else f"(* {a} x{i})"
       for i,a in enumerate(h) if a]
    return "0" if not t else t[0] if len(t)==1 else "(+ "+" ".join(t)+")"

start=time.monotonic()
H=horn(); assert len(H)==521
W=np.array([1,2,3,4,5]*3,dtype=np.int32)
X=(np.arange(1<<15)[:,None]>>np.arange(15)&1).astype(np.int32)
X=X[(X@W)%6==0]
X=X[(X@H.T).min(axis=1)>=0]
seeds=set(); seen=set()
for v in X:
    g=tuple(map(int,v))
    if g in seen: continue
    oo=orbit(g)
    seen.update(oo)
    if count(triple(g),4)==4: seeds.update(oo)
B=np.array(sorted(seeds),dtype=np.int32)
assert all(count(triple(tuple(map(int,b))),4)==4 for b in B)
print("rank 6 exact binary-gap translating witnesses with at least four tableaux",
      len(B),"by total gap",sorted(Counter(map(int,B.sum(axis=1))).items()),flush=True)
del X

@cache
def cost(x):
    run=s=0
    for j in range(5):
        run=0 if x>>j&1 else run+1
        s+=run
    return s
def faces(d):
    for m in combinations_with_replacement(range(1,32),3):
        if m<=tuple(sorted(int(f"{x:05b}"[::-1],2) for x in m)) and 10-sum(map(cost,m))==d:
            yield m

def screen(m):
    supp=np.array([bool(v>>j&1) for v in m for j in range(5)])
    bits=np.flatnonzero(supp); k=len(bits)
    F=facets(np.vstack((np.eye(k,dtype=np.int32),H[:,bits])))
    w=W[bits]
    p=next(j for j,a in enumerate(w) if a in (1,5))
    D=np.eye(k,dtype=np.int32)
    for j in range(k):
        a=(-int(w[j])*pow(int(w[p]),-1,6))%6
        D[p,j]=6 if j==p else (a if 2*a<=6 else a-6)
    A=F@D; div=np.gcd.reduce(abs(A),axis=1); A//=div[:,None]
    local=B[~B[:,~supp].any(axis=1)][:,bits]
    sl=local@F.T
    assert np.all(sl%div==0) and np.all(sl>=0)
    sl//=div
    # Only facet slacks above one can obstruct subtracting a seed from
    # a strict boundary. Keep only the strongest translate exclusions.
    ex=np.unique(np.maximum(sl-1,0),axis=0)
    ex=ex[np.argsort(ex.sum(axis=1),kind="stable")]
    keep=np.ones(len(ex),dtype=bool)
    for i,row in enumerate(ex):
        if not keep[i]: continue
        keep[i+1:] &= ~np.all(ex[i+1:]>=row,axis=1)
    ex=ex[keep]
    if len(ex) and not ex[0].any(): return "one witness",None,1
    conf=cfg(); z=ctx(conf); delcfg(conf)
    def run(q): return ev(z,q.encode()).decode().strip()
    try:
        init="(set-option :timeout 1800)"+"".join(f"(declare-const x{i} Int)" for i in range(k))
        init+="".join(f"(define-fun f{i} () Int {form(a)})(assert (>= f{i} 1))" for i,a in enumerate(A))
        for row in ex:
            init+="(assert (or "+" ".join(f"(<= f{i} {row[i]})" for i in np.flatnonzero(row))+"))"
        assert not run(init)
        r=run("(check-sat)")
        if r!="sat": return r,None,len(ex)
        # Descend below the uncovered point to an actual minimal
        # relative-interior generator, never using a partition-size bound.
        def model():
            v=run("(get-value ("+" ".join(f"x{i}" for i in range(k))+"))")
            u=re.findall(r"\(x\d+ (\d+|\(- \d+\))\)",v)
            assert len(u)==k,v
            return np.array([-int(a[3:-1]) if a.startswith("(") else int(a) for a in u])
        x=model()
        assert not run("".join(f"(assert (<= f{i} {b}))" for i,b in enumerate(A@x)))
        while True:
            g=D@x
            obj=form(D.sum(axis=0))
            assert not run(f"(assert (< {obj} {sum(g)}))")
            r=run("(check-sat)")
            if r=="unsat": break
            if r!="sat": return "descent timeout",None,len(ex)
            x=model()
        g=np.zeros(15,dtype=np.int32); g[bits]=D@x
        assert min(H@g)>0
        t=triple(tuple(map(int,g))); h=count(t,4)
        if h<=3:
            d=10-sum(map(cost,m))
            print("SMALL MINIMUM",m,t,list(tabs(*t)),
                  [count(tuple(tuple(M*y for y in p) for p in t)) for M in range(2,d+2)],flush=True)
        return "uncovered minimum",(tuple(map(int,g)),h),len(ex)
    finally:
        done(z)

for d in (10,9,8,7,6):
    states=Counter(); uncovered=[]; witnesscounts=Counter()
    for m in faces(d):
        if time.monotonic()-start>243: break
        r,pt,nw=screen(m); states[r]+=1; witnesscounts[nw]+=1
        if pt is not None: uncovered.append((m,pt))
    print("rank 6 d",d,"unbounded translating-witness coverage",dict(states),
          "exclusion-clause counts",sorted(witnesscounts.items()),
          "first uncovered minimal boundaries (gaps,capped H1)",uncovered[:2],
          "seconds",round(time.monotonic()-start,2),flush=True)
    if time.monotonic()-start>243: break
```
