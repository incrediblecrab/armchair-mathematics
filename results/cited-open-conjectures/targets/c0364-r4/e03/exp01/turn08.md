```python
from itertools import islice
from functools import reduce
from collections import Counter
from math import gcd
import ctypes as C, ctypes.util, re
from sympy import Matrix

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

def count(t): return sum(1 for _ in tabs(*t))
def scale(t,M): return tuple(tuple(M*j for j in p) for p in t)
def add(*a): return tuple(map(sum,zip(*a)))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))

def full_cone(n):
    k=n-1+n*(n+1)//2-1; zero=(0,)*k
    basis=tuple(tuple(int(i==j) for j in range(k)) for i in range(k))
    lam=[add(zero,*basis[i:n-1]) for i in range(n)]
    t=[[zero]*n for _ in range(n)]
    it=iter(basis[n-1:])
    for i in range(n):
        for j in range(i+1):
            if (i,j)!=(n-1,n-1): t[i][j]=next(it)
    mu=[add(*(row[j] for row in t)) for j in range(n)]
    nu=[add(lam[i],*t[i]) for i in range(n)]
    G=tuple(sub(u[i],u[i+1]) for u in (lam,mu) for i in range(n-1))
    G+=tuple(sub(nu[i],nu[i+1]) for i in reversed(range(n-1)))
    A=set(basis)
    for i in range(1,n):
        for j in range(i+1):
            A.add(sub(add(lam[i-1],*t[i-1][:j]),add(lam[i],*t[i][:j+1])))
        for j in range(1,i+1):
            A.add(sub(add(zero,*(t[h][j-1] for h in range(i))),
                      add(zero,*(t[h][j] for h in range(i+1)))))
    A.discard(zero)
    return k,sorted(A),G,(lam,mu,nu)

P,I,S=C.c_void_p,C.c_int,C.c_char_p
def bind(lib,s,r,*args):
    f=getattr(lib,s); f.argtypes=args; f.restype=r
    return f
isl=C.CDLL(ctypes.util.find_library("isl"))
def ib(s,r,*args): return bind(isl,"isl_"+s,r,*args)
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
    def f(h): return " + ".join(f"{a}*x{i}" for i,a in enumerate(h) if a) or "0"
    text="{ ["+",".join(f"x{i}" for i in range(k))+"] : "+" and ".join(
        [f(h)+" >= 0" for h in raw]+[f(h)+" = 0" for h in wall])+" }"
    b=red(detect(read(ic,text.encode()))); assert b
    L=getlist(b); A=[]; E=[]
    for i in range(ncon(L)):
        c=at(L,i); row=[]
        for j in range(k):
            v=co(c,3,j); row.append(num(v)); vf(v)
        (E if eq(c) else A).append(tuple(row)); cf(c)
    lf(L); bf(b)
    return A,E

def egcd(a,b):
    if b==0: return abs(a),1 if a>=0 else -1,0
    g,x,y=egcd(b,a%b)
    return g,y,x-(a//b)*y

def ker(E,k):
    # Each step changes the column basis unimodularly, then drops a pivot.
    U=Matrix.eye(k)
    for h in E:
        v=list(map(int,Matrix([h])*U))
        if not any(v): continue
        p=next(i for i,a in enumerate(v) if a)
        if p: U.col_swap(0,p); v[0],v[p]=v[p],v[0]
        for j in range(1,len(v)):
            if not v[j]: continue
            a,b=v[0],v[j]; g,s,t=egcd(a,b)
            c,d=U[:,0],U[:,j]
            U[:,0]=s*c+t*d; U[:,j]=(-b//g)*c+(a//g)*d
            v[0],v[j]=g,0
        U=U[:,1:]
    assert Matrix(E)*U==Matrix.zeros(len(E),U.cols)
    return U

z3=C.CDLL(ctypes.util.find_library("z3"))
def zb(s,r,*args): return bind(z3,"Z3_"+s,r,*args)
cfg=zb("mk_config",P); ctx=zb("mk_context",P,P); delcfg=zb("del_config",None,P)
done=zb("del_context",None,P); ev=zb("eval_smtlib2_string",S,P,S)
def form(h):
    t=[f"x{i}" if a==1 else f"(- x{i})" if a==-1 else f"(* {a} x{i})"
       for i,a in enumerate(h) if a]
    return "0" if not t else t[0] if len(t)==1 else "(+ "+" ".join(t)+")"

def generators(A,grade):
    k=len(grade); names=[f"x{i}" for i in range(k)]; F=list(map(form,A))
    conf=cfg(); z=ctx(conf); delcfg(conf)
    def run(s): return ev(z,s.encode()).decode().strip()
    def model():
        res=run("(check-sat)")
        if res=="unsat": return None
        assert res=="sat",res
        v=run("(get-value ("+" ".join(names)+"))")
        nums=re.findall(r"\(x\d+ (\d+|\(- \d+\))\)",v)
        assert len(nums)==k,v
        return tuple(-int(a[3:-1]) if a.startswith("(") else int(a) for a in nums)
    out=[]
    try:
        run("(set-option :timeout 10000)"+"".join(f"(declare-const {x} Int)" for x in names))
        run("".join(f"(assert (>= {f} 1))" for f in F))
        while True:
            x=model()
            if x is None: return out
            run("(push)"+"".join(f"(assert (<= {f} {dot(h,x)}))" for f,h in zip(F,A)))
            lo=0; hi=dot(grade,x)
            while lo<hi:
                m=(lo+hi)//2
                run(f"(push)(assert (<= {form(grade)} {m}))")
                y=model(); run("(pop)")
                if y is None: lo=m+1
                else: hi=dot(grade,y); x=y
            run("(pop)")
            cap=[dot(a,x) for a in A]
            assert min(cap)>=1
            terms=[f"(< {f} {b})" for f,b in zip(F,cap) if b>1]
            run("(assert "+("(or "+" ".join(terms)+")" if terms else "false")+")")
            out.append((x,cap))
    finally:
        done(z)

k,raw,G,T=full_cone(6)
total=Counter()
for masks in [(5,21,26),(6,21,26),(7,10,26),(9,21,22),(9,21,26)]:
    wall=[g for j,g in enumerate(G) if not (masks[j//5]>>(j%5)&1)]
    A,E=facets(k,raw,wall); U=ker(E,k)
    def project(h): return tuple(map(int,Matrix([h])*U))
    rows=[project(h) for h in A]; div=[reduce(gcd,h,0) for h in rows]
    AA=[tuple(y//d for y in h) for h,d in zip(rows,div)]
    assert U.cols-Matrix([project(h) for h in G]).rank()==2
    pts=generators(AA,project((1,)*k)); hist=Counter()
    for v,slacks in pts:
        x=tuple(map(int,U*Matrix(v)))
        assert min(x)>=0 and all(dot(h,x)>=0 for h in raw) and all(dot(h,x)==0 for h in wall)
        t=tuple(tuple(dot(h,x) for h in arr) for arr in T)
        h=count(t); h2=count(scale(t,2))
        hist[h,h2]+=1; total[h,h2]+=1
        if h<=3:
            print("small candidate",masks,t,list(tabs(*t)),"H2,H3",h2,count(scale(t,3)),flush=True)
    print("masks",masks,"facet divisibilities",dict(Counter(div)),
          "exhausted",len(pts),"minimal hives; exact (H1,H2)",sorted(hist.items()),flush=True)
print("five exceptional faces combined",sorted(total.items()))
```
