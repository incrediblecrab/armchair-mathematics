```python
from itertools import combinations, combinations_with_replacement, permutations, islice
from functools import cache, reduce
from collections import Counter
from math import gcd, comb
import ctypes as C, ctypes.util, re, time, hashlib

def tableaux(a,b,c):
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
                if left==0:
                    nxt=tuple(x+y for x,y in zip(u,row))+u[i+1:]
                    yield from rows(i+1,nxt,row,T+(row,))
                return
            for z in range(max(0,left-suf[j+1]),1+min(left,cap[j],lim[j]-L+left)):
                yield from fill(j+1,left-z,row+(z,))
        yield from fill(0,L,())
    yield from rows(0,(0,)*n,(),())

def count(t,cap=None):
    return sum(1 for _ in islice(tableaux(*t),cap))
def prim(h):
    d=reduce(gcd,h,0)
    return tuple(x//d for x in h) if d else tuple(h)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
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
    if v%n: return None
    return a,b,tuple(v//n-x for x in reversed(c))
def scale(t,M): return tuple(tuple(M*j for j in x) for x in t)
def support(n,m):
    return tuple(m[i//(n-1)]>>(i%(n-1))&1 for i in range(3*(n-1)))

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
    k=len(A[0])
    N=[f"x{i}" for i in range(k)]
    def f(h): return " + ".join(f"{a}*{s}" for a,s in zip(h,N) if a) or "0"
    text="{ ["+",".join(N)+"] : "+" and ".join(f(h)+" >= 0" for h in sorted(set(A)))+" }"
    b=read(ic,text.encode()); assert b
    b=red(b); assert b
    L=getlist(b); out=[]
    for i in range(ncon(L)):
        c=at(L,i); assert not eq(c)
        u=[]
        for j in range(k):
            v=co(c,3,j); u.append(num(v)); vf(v)
        out.append(prim(u)); cf(c)
    lf(L); bf(b)
    return sorted(set(out))

z3=C.CDLL(ctypes.util.find_library("z3"))
def zb(s,r,*args): return bind(z3,"Z3_"+s,r,*args)
cfg=zb("mk_config",P); ctx=zb("mk_context",P,P); delcfg=zb("del_config",None,P)
done=zb("del_context",None,P); ev=zb("eval_smtlib2_string",S,P,S)
def sm(h):
    terms=[f"x{i}" if a==1 else f"(- x{i})" if a==-1 else f"(* {a} x{i})"
           for i,a in enumerate(h) if a]
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"

def sweep(n,m,d,deadline):
    supp=support(n,m)
    active=[i for i,b in enumerate(supp) if b]
    k=len(active); w=[1+i%(n-1) for i in active]
    p=next(i for i,v in enumerate(w) if gcd(v,n)==1)
    D=[[int(i==j) for j in range(k)] for i in range(k)]
    for j in range(k):
        a=(-w[j]*pow(w[p],-1,n))%n
        D[p][j]=n if j==p else (a if 2*a<=n else a-n)
    raw=list(map(tuple,D))
    for h in horn(n):
        row=tuple(sum(h[u]*D[i][j] for i,u in enumerate(active)) for j in range(k))
        assert any(row)
        raw.append(prim(row))
    A=facets(raw)
    grade=tuple(map(sum,zip(*D))); obj=sm(grade); forms=list(map(sm,A))
    names=" ".join(f"x{i}" for i in range(k))
    perms=[]
    for perm in permutations(range(3)):
        for rev in (False,True):
            permidx=tuple(i*(n-1)+(n-2-j if rev else j) for i in perm for j in range(n-1))
            if tuple(supp[i] for i in permidx)==supp: perms.append(permidx)
    def decode(x):
        g=[0]*len(supp)
        for i,h in zip(active,D): g[i]=dot(h,x)
        return tuple(g)
    def encode(g):
        x=[g[i] for i in active]
        a=x[p]-sum(D[p][j]*x[j] for j in range(k) if j!=p)
        assert a%n==0
        x[p]=a//n
        return tuple(x)
    conf=cfg(); z=ctx(conf); delcfg(conf)
    def run(s): return ev(z,s.encode()).decode().strip()
    def model():
        res=run("(check-sat)")
        if res=="unsat": return None
        if res!="sat": raise TimeoutError(res)
        v=run("(get-value ("+names+"))")
        nums=re.findall(r"\(x\d+ (\d+|\(- \d+\))\)",v)
        assert len(nums)==k,v
        return tuple(-int(a[3:-1]) if a.startswith("(") else int(a) for a in nums)
    points=set(); hits=[]; state="complete"; orbits=0
    try:
        run("(set-option :timeout 18000)"+"".join(f"(declare-const x{i} Int)" for i in range(k)))
        run("".join(f"(assert (>= {f} 1))" for f in forms))
        while True:
            if time.monotonic()>deadline: state="time slice"; break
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
            g=decode(x)
            orb={tuple(g[i] for i in pi) for pi in perms}
            assert not (points & orb)
            points.update(orb); orbits+=1; clauses=[]
            for gg in sorted(orb):
                xx=encode(gg); assert decode(xx)==gg
                cap=[dot(a,xx) for a in A]; assert min(cap)>=1
                terms=[f"(< {f} {v})" for f,v in zip(forms,cap) if v>1]
                clauses.append("(assert "+("(or "+" ".join(terms)+")" if terms else "false")+")")
                assert all(dot(h,gg)>0 for h in horn(n))
                t=triple(n,gg); h=count(t,4)
                assert h>0
                if h<4: hits.append((t,list(tableaux(*t)),[count(scale(t,j)) for j in range(2,d+2)]))
            run("".join(clauses))
    except TimeoutError as e:
        state=f"solver timeout: {e}"
    finally:
        done(z)
    return state,points,orbits,hits

assert count(((2,1,0),(2,1,0),(3,2,1)))==2
start=time.monotonic()
for n in (4,5):
    bins=Counter(); labels=Counter(); orbits=Counter(); records=[]; complete=True
    for d,m in sorted(((d,m) for d,m in faces(n) if d>=3),reverse=True):
        if time.monotonic()>start+245:
            complete=False; print("not reached",n,d,m); break
        status,points,o,hits=sweep(n,m,d,start+240)
        complete &= status=="complete"
        bins[d]+=1; labels[d]+=len(points); orbits[d]+=o
        records.extend((m,g) for g in points)
        if hits or d>=5 or status!="complete":
            print("face",n,d,m,status,"minima",len(points),"orbits",o,"base<4",hits,flush=True)
            print("by total gap",sorted(Counter(map(sum,points)).items()),flush=True)
    digest=hashlib.sha256(repr(sorted(records)).encode()).hexdigest()
    print("rank",n,"exhausted",complete,"faces,minima,stabilizer-orbits by dimension",
          sorted((d,bins[d],labels[d],orbits[d]) for d in bins),"sha256",digest,flush=True)
    for d,m in faces(n):
        if d!=2: continue
        g=support(n,m); t=triple(n,g)
        if not t or not all(dot(h,g)>0 for h in horn(n)) or count(t,4)!=3: continue
        words=[tuple("".join(str(j+1)*v for j,v in enumerate(row)) for row in T)
               for T in tableaux(*t)]
        print("base-three control",n,m,t,words,"H(1..3)",[count(scale(t,j)) for j in (1,2,3)],flush=True)
print("elapsed",round(time.monotonic()-start,2))
```
