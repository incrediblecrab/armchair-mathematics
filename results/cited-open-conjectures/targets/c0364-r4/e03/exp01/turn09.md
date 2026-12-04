```python
from itertools import combinations, combinations_with_replacement, permutations, islice
from functools import cache
from collections import Counter
from math import gcd, comb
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
def triple(n,g):
    a,b,c=(tuple(sum(g[i+j:i+n-1]) for j in range(n)) for i in range(0,len(g),n-1))
    s=sum(a)+sum(b)+sum(c)
    assert s%n==0
    return a,b,tuple(s//n-x for x in reversed(c))
def scale(t,M): return tuple(tuple(M*j for j in p) for p in t)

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
                        H.add(w[I]+w[J]+w[tuple(n-1-x for x in reversed(K))])
    return np.array(sorted(H),dtype=np.int64)
def faces(n,d):
    L=n-1
    rev={x:int(f"{x:0{L}b}"[::-1],2) for x in range(1,1<<L)}
    cost={}
    for x in rev:
        run=t=0
        for j in range(L):
            run=0 if x>>j&1 else run+1
            t+=run
        cost[x]=t
    for m in combinations_with_replacement(rev,3):
        if m<=tuple(sorted(rev[x] for x in m)) and comb(L,2)-sum(cost[x] for x in m)==d:
            yield m

P,I,S=C.c_void_p,C.c_int,C.c_char_p
def bind(lib,name,result,*args):
    f=getattr(lib,name); f.argtypes=args; f.restype=result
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
def facets(A):
    k=A.shape[1]
    A=A//np.gcd.reduce(abs(A),axis=1)[:,None]
    N=[f"x{i}" for i in range(k)]
    def f(h): return " + ".join(f"{a}*{s}" for a,s in zip(h,N) if a)
    text="{ ["+",".join(N)+"] : "+" and ".join(f(h)+" >= 0" for h in np.unique(A,axis=0))+" }"
    b=red(detect(read(ic,text.encode()))); assert b
    L=getlist(b); out=[]; full=True
    for i in range(ncon(L)):
        c=at(L,i); full &= not eq(c); h=[]
        for j in range(k):
            v=co(c,3,j); h.append(num(v)); vf(v)
        cf(c); out.append(h)
    lf(L); bf(b)
    return np.array(out,dtype=np.int64) if full else None

def egcd(a,b):
    if b==0: return abs(a),1 if a>=0 else -1,0
    g,x,y=egcd(b,a%b)
    return g,y,x-(a//b)*y
def basis(w,n):
    k=len(w); B=np.eye(k,dtype=np.int64)
    p=next((j for j,x in enumerate(w) if gcd(x,n)==1),None)
    if p is not None:
        for j in range(k):
            a=(-w[j]*pow(w[p],-1,n))%n
            B[p,j]=n if j==p else (a if 2*a<=n else a-n)
    else:
        v=w[:]
        for j in range(1,k):
            a,b=v[0],v[j]
            g,s,t=egcd(a,b)
            c,e=B[:,0].copy(),B[:,j].copy()
            B[:,0],B[:,j]=s*c+t*e,(-b//g)*c+(a//g)*e
            v[0],v[j]=g,0
        B[:,0]*=n//gcd(v[0],n)
    assert not np.any((np.array(w)@B)%n)
    return B

z3=C.CDLL(ctypes.util.find_library("z3"))
def zb(s,r,*args): return bind(z3,"Z3_"+s,r,*args)
cfg=zb("mk_config",P); ctx=zb("mk_context",P,P); delcfg=zb("del_config",None,P)
done=zb("del_context",None,P); ev=zb("eval_smtlib2_string",S,P,S)
def form(h):
    t=[f"x{i}" if a==1 else f"(- x{i})" if a==-1 else f"(* {a} x{i})"
       for i,a in enumerate(h) if a]
    return "0" if not t else t[0] if len(t)==1 else "(+ "+" ".join(t)+")"

def sweep(n,m,d,deadline):
    L=n-1
    supp=tuple(m[i//L]>>(i%L)&1 for i in range(3*L))
    active=[j for j,b in enumerate(supp) if b]; k=len(active)
    H=horn(n)[:,active]
    if not np.all(np.any(H,axis=1)): return None
    F=facets(np.concatenate((np.eye(k,dtype=np.int64),H)))
    if F is None: return None
    D=basis([1+j%L for j in active],n)
    A=F@D
    div=np.gcd.reduce(abs(A),axis=1)
    A=A//div[:,None]
    grade=D.sum(axis=0); obj=form(grade)
    perms=[]
    for p in permutations(range(3)):
        for rv in (False,True):
            perm=tuple(i*L+(L-1-j if rv else j) for i in p for j in range(L))
            if tuple(supp[i] for i in perm)==supp:
                perms.append([active.index(perm[j]) for j in active])
    conf=cfg(); z=ctx(conf); delcfg(conf)
    def run(q): return ev(z,q.encode()).decode().strip()
    X=" ".join(f"x{i}" for i in range(k))
    def model():
        res=run("(check-sat)")
        if res=="unsat": return None
        if res!="sat": raise TimeoutError(res)
        v=run("(get-value ("+X+"))")
        nums=re.findall(r"\(x\d+ (\d+|\(- \d+\))\)",v)
        assert len(nums)==k,v
        return np.array([-int(a[3:-1]) if a.startswith("(") else int(a) for a in nums],dtype=np.int64)
    pts=set(); hits=[]; state="complete"
    try:
        init="(set-option :timeout 2500)"+"".join(f"(declare-const x{i} Int)" for i in range(k))
        init+="".join(f"(define-fun f{i} () Int {form(a)})(assert (>= f{i} 1))" for i,a in enumerate(A))
        assert not run(init)
        while True:
            if time.monotonic()>deadline: state="time slice"; break
            x=model()
            if x is None: break
            run("(push)"+"".join(f"(assert (<= f{i} {v}))" for i,v in enumerate(A@x)))
            while True:
                b=int(grade@x)
                if b==k: break
                run(f"(assert (< {obj} {b}))")
                y=model()
                if y is None: break
                x=y
            run("(pop)")
            g=D@x
            orb={tuple(map(int,g[pi])) for pi in perms}
            assert not (pts & orb)
            pts.update(orb); clauses=[]
            for gg in sorted(orb):
                sl=F@gg
                assert not np.any(sl%div) and min(sl)>0 and min(H@gg)>0
                low=sl//div
                terms=[f"(< f{i} {low[i]})" for i in np.flatnonzero(low>1)]
                clauses.append("(assert "+("(or "+" ".join(terms)+")" if terms else "false")+")")
                full=[0]*(3*L)
                for j,v in zip(active,gg): full[j]=v
                t=triple(n,full); h=count(t,4)
                assert h>0
                if h<=3:
                    hits.append((t,list(tabs(*t)),[count(scale(t,j)) for j in range(2,d+2)]))
            assert not run("".join(clauses))
    except TimeoutError:
        state="solver timeout"
    finally:
        done(z)
    return state,len(pts),hits

start=time.monotonic(); n=6
assert count(((2,1,0),(2,1,0),(3,2,1)))==2 and len(horn(6))==521
for d in (3,4,5,6,7,8,9,10):
    masks=list(faces(n,d)); status=Counter(); minima=Counter(); missing=[]; hits=[]
    for j,m in enumerate(masks):
        if time.monotonic()>start+245: break
        res=sweep(n,m,d,min(start+245,time.monotonic()+5))
        if res is None: status["not strict"]+=1; continue
        st,k,h=res; status[st]+=1; minima[st]+=k
        if st!="complete": missing.append((m,k))
        if h: print("LOW COEFFICIENT",m,d,h,flush=True)
        hits+=h
    else:
        j=len(masks)
    print("rank",n,"expected d",d,"masks visited",j,"of",len(masks),"states",dict(status),
          "minimal boundaries",dict(minima),"unfinished faces and minima already checked",missing,
          "low hits",len(hits),"elapsed",round(time.monotonic()-start,2),flush=True)
    if j<len(masks): break
```
