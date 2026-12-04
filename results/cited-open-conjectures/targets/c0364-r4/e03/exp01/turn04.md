```python
from itertools import combinations, combinations_with_replacement, islice
from functools import cache, reduce
from collections import Counter
from math import gcd, comb
import ctypes as C, ctypes.util, re, time
from sympy import Matrix

def tabs(a,b,c):
    n=len(c)
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return
    def rows(i,used,prev,T):
        if i==n:
            yield T
            return
        L=c[i]-a[i]
        cap=[b[j]-used[j] for j in range(i+1)]
        for j in range(1,i+1): cap[j]=min(cap[j],used[j-1]-used[j])
        lim=[L]*(i+1)
        if i:
            lim[0]=a[i-1]-a[i]
            for j in range(1,i+1): lim[j]=lim[j-1]+prev[j-1]
        suf=[0]*(i+2)
        for j in reversed(range(i+1)): suf[j]=suf[j+1]+cap[j]
        def fill(j,left,row):
            if j==i+1:
                if not left:
                    u=tuple(x+y for x,y in zip(used,row))+used[i+1:]
                    yield from rows(i+1,u,row,T+(row,))
                return
            for z in range(max(0,left-suf[j+1]),1+min(left,cap[j],lim[j]-L+left)):
                yield from fill(j+1,left-z,row+(z,))
        yield from fill(0,L,())
    yield from rows(0,(0,)*n,(),())

def count(t,cap=None):
    return sum(1 for _ in islice(tabs(*t),cap))
def prim(h):
    d=reduce(gcd,h,0)
    return tuple(x//d for x in h) if d else tuple(h)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def plus(*v): return tuple(map(sum,zip(*v)))
def neg(v): return tuple(-x for x in v)
def sub(a,b): return plus(a,neg(b))

@cache
def horn(n):
    H=set()
    for r in range(1,n):
        U=list(combinations(range(n),r))
        p={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in U}
        w={I:tuple(n*sum(x<j for x in I)-r*j for j in range(1,n)) for I in U}
        for I in U:
            for J in U:
                for K in U:
                    if count((p[I],p[J],p[K]),2)==1:
                        H.add(prim(w[I]+w[J]+w[tuple(n-1-x for x in reversed(K))]))
    return sorted(H)

def faces(n):
    k=n-1
    for m in combinations_with_replacement(range(1,1<<k),3):
        if m>tuple(sorted(int(f"{x:0{k}b}"[::-1],2) for x in m)): continue
        d=comb(k,2)
        for x in m:
            run=0
            for j in range(k):
                run=0 if x>>j&1 else run+1
                d-=run
        yield d,m

@cache
def tableau_cone(n):
    # Coordinates are lambda gaps followed by row counts t[i,j].
    # Determinant normalization sets lambda[-1]=0 and t[n-1,n-1]=mu[-1]=0.
    k=n-1+n*(n+1)//2-1
    zero=(0,)*k
    basis=tuple(tuple(int(i==j) for j in range(k)) for i in range(k))
    lam=[plus(zero,*basis[i:n-1]) for i in range(n)]
    t=[[zero]*n for _ in range(n)]
    it=iter(basis[n-1:])
    for i in range(n):
        for j in range(i+1):
            if (i,j)!=(n-1,n-1): t[i][j]=next(it)
    mu=list(map(plus,*t)) if False else [plus(*(t[i][j] for i in range(n))) for j in range(n)]
    nu=[plus(lam[i],*t[i]) for i in range(n)]
    G=tuple(sub(u[i],u[i+1]) for u in (lam,mu) for i in range(n-1))
    G+=tuple(sub(nu[i],nu[i+1]) for i in reversed(range(n-1)))
    A=set(basis)
    for i in range(1,n):
        for j in range(i+1):
            A.add(sub(plus(lam[i-1],*t[i-1][:j]),plus(lam[i],*t[i][:j+1])))
        for j in range(1,i+1):
            A.add(sub(plus(zero,*(t[h][j-1] for h in range(i))),
                      plus(zero,*(t[h][j] for h in range(i+1)))))
    A.discard(zero)
    return k,sorted(A),G,(lam,mu,nu)

P,I,S=C.c_void_p,C.c_int,C.c_char_p
def bind(lib,name,result,*args):
    f=getattr(lib,name); f.argtypes=args; f.restype=result
    return f
isl=C.CDLL(ctypes.util.find_library("isl"))
def ib(name,result,*args): return bind(isl,"isl_"+name,result,*args)
ic=ib("ctx_alloc",P)()
read=ib("basic_set_read_from_str",P,P,S)
detect=ib("basic_set_detect_equalities",P,P)
red=ib("basic_set_remove_redundancies",P,P)
getlist=ib("basic_set_get_constraint_list",P,P)
ncon=ib("constraint_list_n_constraint",I,P)
at=ib("constraint_list_get_constraint",P,P,I)
eq=ib("constraint_is_equality",I,P)
co=ib("constraint_get_coefficient_val",P,P,I,I)
num=ib("val_get_num_si",C.c_long,P)
vf=ib("val_free",P,P); cf=ib("constraint_free",P,P)
lf=ib("constraint_list_free",P,P); bf=ib("basic_set_free",P,P)

def facets(k,raw,wall):
    N=[f"x{i}" for i in range(k)]
    def f(h): return " + ".join(f"{a}*{s}" for a,s in zip(h,N) if a) or "0"
    text="{ ["+",".join(N)+"] : "+" and ".join(
        [f(h)+" >= 0" for h in raw]+[f(h)+" = 0" for h in wall])+" }"
    b=read(ic,text.encode()); assert b
    b=detect(b); assert b
    b=red(b); assert b
    L=getlist(b); A=[]; E=[]
    for i in range(ncon(L)):
        c=at(L,i); row=[]
        for j in range(k):
            v=co(c,3,j); row.append(num(v)); vf(v)
        (E if eq(c) else A).append(prim(row)); cf(c)
    lf(L); bf(b)
    return sorted(set(A)),sorted(set(E))
def rank(M): return Matrix(M).to_DM().rank() if M else 0

def describe(n,m):
    k,raw,G,T=tableau_cone(n)
    active=[j for j in range(len(G)) if m[j//(n-1)]>>(j%(n-1))&1]
    if any(not any(h[j] for j in active) for h in horn(n)): return None
    wall=[g for j,g in enumerate(G) if j not in active]
    A,E=facets(k,raw,wall)
    r=rank(E); rg=rank([*E,*G])
    if rg-r!=len(active): return None
    return k,A,E,G,T,k-rg

z3=C.CDLL(ctypes.util.find_library("z3"))
def zb(name,result,*args): return bind(z3,"Z3_"+name,result,*args)
cfg=zb("mk_config",P); ctx=zb("mk_context",P,P); delcfg=zb("del_config",None,P)
done=zb("del_context",None,P); ev=zb("eval_smtlib2_string",S,P,S)
def sm(h):
    v=[f"x{i}" if a==1 else f"(- x{i})" if a==-1 else f"(* {a} x{i})"
       for i,a in enumerate(h) if a]
    return "0" if not v else v[0] if len(v)==1 else "(+ "+" ".join(v)+")"

def sweep(n,m,desc,deadline):
    k,A,E,G,T,d=desc
    X=[f"x{i}" for i in range(k)]; forms=list(map(sm,A)); grade=sm((1,)*k)
    conf=cfg(); z=ctx(conf); delcfg(conf)
    def run(s): return ev(z,s.encode()).decode().strip()
    def model():
        res=run("(check-sat)")
        if res=="unsat": return None
        if res!="sat": raise TimeoutError(res)
        v=run("(get-value ("+" ".join(X)+"))")
        nums=re.findall(r"\(x\d+ (\d+|\(- \d+\))\)",v)
        assert len(nums)==k,v
        return tuple(-int(a[3:-1]) if a.startswith("(") else int(a) for a in nums)
    stat=Counter(); boundaries=set(); hits=[]; state="complete"; example=None
    try:
        run("(set-option :timeout 4500)"+"".join(f"(declare-const {x} Int)" for x in X))
        run("".join(f"(assert (= {sm(h)} 0))" for h in E)
            +"".join(f"(assert (>= {f} 1))" for f in forms))
        while True:
            if time.monotonic()>deadline: state="time slice"; break
            x=model()
            if x is None: break
            cap=[dot(a,x) for a in A]
            run("(push)"+"".join(f"(assert (<= {f} {v}))" for f,v in zip(forms,cap)))
            lo=0; hi=sum(x)
            while lo<hi:
                mid=(lo+hi)//2
                run(f"(push)(assert (<= {grade} {mid}))")
                y=model(); run("(pop)")
                if y is None: lo=mid+1
                else: hi=sum(y); x=y
            run("(pop)")
            cap=[dot(a,x) for a in A]
            assert min(x)>=0 and min(cap)>=1 and all(dot(h,x)==0 for h in E)
            terms=[f"(< {f} {v})" for f,v in zip(forms,cap) if v>1]
            run("(assert "+("(or "+" ".join(terms)+")" if terms else "false")+")")
            t=tuple(tuple(dot(a,x) for a in u) for u in T)
            g=tuple(dot(a,x) for a in G)
            assert all(dot(h,g)>0 for h in horn(n))
            h=count(t,4); assert h>0
            stat[h]+=1; boundaries.add(t)
            if h<=3:
                seq=[count(tuple(tuple(M*y for y in u) for u in t)) for M in range(2,d+2)]
                hits.append((t,list(tabs(*t)),seq,x))
            if example is None: example=(t,x)
    except TimeoutError:
        state="solver timeout"
    finally:
        done(z)
    return state,dict(stat),len(boundaries),hits,example

assert count(((2,1,0),(2,1,0),(3,2,1)))==2
start=time.monotonic()
for n in (4,5):
    bins=Counter(); excluded=Counter(); mismatches=[]; tasks=[]
    for predicted,m in faces(n):
        desc=describe(n,m)
        if desc is None: excluded[predicted]+=1; continue
        d=desc[-1]; bins[d]+=1
        if d!=predicted: mismatches.append((m,predicted,d))
        if d==2: tasks.append((m,desc))
    print("rank",n,"strict support orbits by actual fiber dimension",sorted(bins.items()),
          "excluded",sum(excluded.values()),"dimension mismatches",mismatches,flush=True)
    total=Counter(); boundary_total=0; examples=[]
    for m,desc in tasks:
        state,stat,b,hits,example=sweep(n,m,desc,min(start+250,time.monotonic()+12))
        total.update(stat); boundary_total+=b
        print("d2:",n,m,"facets",len(desc[1]),state,"minimal hives by capped H1",
              stat,"distinct boundaries",b,"H1<4",hits,flush=True)
        if example: examples.append((m,example))
    print("rank",n,"d2 totals",dict(total),boundary_total,flush=True)
    if examples:
        m,(t,x)=examples[0]
        print("first interior generator control",m,t,x,
              "exact H(1),H(2)",count(t),count(tuple(tuple(2*y for y in u) for u in t)),flush=True)
print("elapsed",round(time.monotonic()-start,2))
```
