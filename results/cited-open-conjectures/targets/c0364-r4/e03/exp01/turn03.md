```python
from itertools import combinations, combinations_with_replacement, islice
from functools import cache, reduce
from math import gcd, comb
from collections import Counter
import ctypes as C, ctypes.util, re, time

def tabs(a,b,c):
    n=len(c)
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return
    used=[0]*n
    def rows(i,prev,T):
        if i==n:
            yield T
            return
        L=c[i]-a[i]
        cap=[b[k]-used[k] for k in range(i+1)]
        for k in range(1,i+1): cap[k]=min(cap[k],used[k-1]-used[k])
        lim=[L]*(i+1)
        if i:
            lim[0]=a[i-1]-a[i]
            for k in range(1,i+1): lim[k]=lim[k-1]+prev[k-1]
        suf=[0]*(i+2)
        for k in reversed(range(i+1)): suf[k]=suf[k+1]+cap[k]
        def fill(k,left,row):
            if k==i+1:
                if not left:
                    for j,v in enumerate(row): used[j]+=v
                    yield from rows(i+1,row,T+(row,))
                    for j,v in enumerate(row): used[j]-=v
                return
            for z in range(max(0,left-suf[k+1]),1+min(left,cap[k],lim[k]-L+left)):
                yield from fill(k+1,left-z,row+(z,))
        yield from fill(0,L,())
    yield from rows(0,(),())

def count(t,cap=None):
    return sum(1 for _ in islice(tabs(*t),cap))
def prim(h):
    d=reduce(gcd,h,0)
    return tuple(x//d for x in h) if d else tuple(h)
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
def triple(n,g):
    a,b,c=(tuple(sum(g[i+j:i+n-1]) for j in range(n)) for i in range(0,len(g),n-1))
    v=sum(a)+sum(b)+sum(c)
    assert v%n==0
    return a,b,tuple(v//n-x for x in reversed(c))

def bind(lib,name,result,*args):
    f=getattr(lib,name); f.argtypes=args; f.restype=result
    return f
P,I,S=C.c_void_p,C.c_int,C.c_char_p
isl=C.CDLL(ctypes.util.find_library("isl"))
def ib(name,result,*args): return bind(isl,"isl_"+name,result,*args)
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
    k=len(A[0])
    names=[f"x{i}" for i in range(k)]
    def lin(h): return " + ".join(f"{a}*{s}" for a,s in zip(h,names) if a) or "0"
    text="{ ["+",".join(names)+"] : "+" and ".join(lin(h)+" >= 0" for h in sorted(set(A)))+" }"
    b=read(ic,text.encode()); assert b
    b=red(b); assert b
    L=getlist(b); out=[]; full=True
    for i in range(ncon(L)):
        c=at(L,i); full &= not eq(c); row=[]
        for j in range(k):
            v=co(c,3,j); row.append(num(v)); vf(v)
        out.append(prim(row)); cf(c)
    lf(L); bf(b)
    return sorted(set(out)) if full else None

z3=C.CDLL(ctypes.util.find_library("z3"))
def zb(name,result,*args): return bind(z3,"Z3_"+name,result,*args)
cfg=zb("mk_config",P); ctx=zb("mk_context",P,P); delcfg=zb("del_config",None,P)
done=zb("del_context",None,P); ev=zb("eval_smtlib2_string",S,P,S)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sm(h):
    v=[f"x{i}" if a==1 else f"(- x{i})" if a==-1 else f"(* {a} x{i})"
       for i,a in enumerate(h) if a]
    return "0" if not v else v[0] if len(v)==1 else "(+ "+" ".join(v)+")"

def sweep(n,m,seconds):
    start=time.monotonic()
    active=[i for i in range(3*(n-1)) if m[i//(n-1)]>>(i%(n-1))&1]
    k=len(active); w=[1+i%(n-1) for i in active]
    p=next(i for i,v in enumerate(w) if gcd(v,n)==1)
    D=[[int(i==j) for j in range(k)] for i in range(k)]
    for j in range(k):
        a=(-w[j]*pow(w[p],-1,n))%n
        D[p][j]=n if j==p else (a if 2*a<=n else a-n)
    raw=list(map(tuple,D))
    for h in horn(n):
        row=tuple(sum(h[u]*D[i][j] for i,u in enumerate(active)) for j in range(k))
        if not any(row): return "no strict face",0,{},[],0
        raw.append(prim(row))
    A=facets(raw)
    if A is None: return "no strict face",0,{},[],0
    grade=tuple(map(sum,zip(*D))); obj=sm(grade); forms=list(map(sm,A))
    conf=cfg(); z=ctx(conf); delcfg(conf)
    def run(s): return ev(z,s.encode()).decode().strip()
    def model():
        res=run("(check-sat)")
        if res=="unsat": return None
        if res!="sat": raise TimeoutError(res)
        v=run("(get-value ("+" ".join(f"x{i}" for i in range(k))+"))")
        nums=re.findall(r"\(x\d+ (\d+|\(- \d+\))\)",v)
        assert len(nums)==k,v
        return tuple(-int(a[3:-1]) if a.startswith("(") else int(a) for a in nums)
    stat=Counter(); hits=[]; state="complete"
    try:
        run("(set-option :timeout 3500)"+"".join(f"(declare-const x{i} Int)" for i in range(k)))
        run("".join(f"(assert (>= {f} 1))" for f in forms))
        while True:
            if time.monotonic()-start>seconds: state="time slice"; break
            x=model()
            if x is None: break
            cap=[dot(a,x) for a in A]
            run("(push)"+"".join(f"(assert (<= {f} {v}))" for f,v in zip(forms,cap)))
            lo=k; hi=dot(grade,x)
            while lo<hi:
                mid=(lo+hi)//2
                run(f"(push)(assert (<= {obj} {mid}))")
                y=model(); run("(pop)")
                if y is None: lo=mid+1
                else: hi=dot(grade,y); x=y
            run("(pop)")
            cap=[dot(a,x) for a in A]
            terms=[f"(< {f} {v})" for f,v in zip(forms,cap) if v>1]
            run("(assert "+("(or "+" ".join(terms)+")" if terms else "false")+")")
            g=[0]*(3*(n-1))
            for i,h in zip(active,D): g[i]=dot(h,x)
            assert all(dot(h,g)>0 for h in horn(n))
            t=triple(n,g); h=count(t,4)
            assert h>0
            stat[sum(g)]+=1
            if h<4:
                seq=[count(tuple(tuple(M*y for y in u) for u in t)) for M in range(2,dim+2)]
                hits.append((t,list(tabs(*t)),seq))
    except TimeoutError:
        state="solver timeout"
    finally:
        done(z)
    return state,len(A),dict(sorted(stat.items())),hits,round(time.monotonic()-start,2)

assert count(((2,1,0),(2,1,0),(3,2,1)))==2
assert facets([(1,0),(0,1),(3,2)])==[(0,1),(1,0)]
stop=time.monotonic()+245
for n in (4,5):
    for dim,m in sorted((d,m) for d,m in faces(n) if d>=3):
        if time.monotonic()>stop: break
        res=sweep(n,m,40 if n==4 else 9)
        print("rank",n,"d",dim,"masks",m,
              "(status,facets,minima by total gap,H<4 hits,seconds)",res,flush=True)
```
