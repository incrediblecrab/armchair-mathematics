```python
from itertools import combinations, combinations_with_replacement, islice
from functools import cache, reduce
from math import gcd
from collections import Counter
import ctypes as C, ctypes.util, time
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

def count(t,cap=None):
    return sum(1 for _ in islice(tabs(*t),cap))
def scale(t,M): return tuple(tuple(M*j for j in p) for p in t)
def add(*a): return tuple(map(sum,zip(*a)))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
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
                        h=w[I]+w[J]+w[tuple(n-1-x for x in reversed(K))]
                        q=reduce(gcd,h); H.add(tuple(x//q for x in h))
    return sorted(H)

@cache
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
isl=C.CDLL(ctypes.util.find_library("isl"))
def ib(s,r,*args):
    f=getattr(isl,"isl_"+s); f.argtypes=args; f.restype=r
    return f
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
sample=ib("basic_set_sample_point",P,P)
void=ib("point_is_void",I,P); pf=ib("point_free",P,P)
coord=ib("point_get_coordinate_val",P,P,I,I)

@cache
def lin(h):
    return " + ".join(f"{a}*x{i}" for i,a in enumerate(h) if a) or "0"
@cache
def head(k):
    return "{ ["+",".join(f"x{i}" for i in range(k))+"] : "
def getval(v):
    assert v
    x=num(v); vf(v); return x
def cone(k,raw,wall):
    s=head(k)+" and ".join([lin(h)+" >= 0" for h in raw]+[lin(h)+" = 0" for h in wall])+" }"
    b=red(detect(read(ic,s.encode()))); assert b
    L=getlist(b); A=[]; E=[]
    for i in range(ncon(L)):
        c=at(L,i)
        h=tuple(getval(co(c,3,j)) for j in range(k))
        (E if eq(c) else A).append(h); cf(c)
    lf(L); bf(b)
    return A,E

def unit_slack(k,A,E):
    # If integral, this point dominates nothing else in the relative interior,
    # and every interior lattice point is its translate by a cone lattice point.
    text=head(k)+" and ".join([lin(h)+" = 1" for h in A]+[lin(h)+" = 0" for h in E])+" }"
    p=sample(read(ic,text.encode())); assert p
    if void(p):
        pf(p); return None
    x=tuple(getval(coord(p,3,j)) for j in range(k)); pf(p)
    assert all(dot(h,x)==1 for h in A) and all(dot(h,x)==0 for h in E)
    return x

def rank(A): return Matrix(A).to_DM().rank() if A else 0
start=time.monotonic()
for n in (4,5,6):
    k,raw,G,T=full_cone(n); L=n-1
    H=horn(n); HS=[sum((x!=0)<<j for j,x in enumerate(h)) for h in H]
    R={x:int(f"{x:0{L}b}"[::-1],2) for x in range(1,1<<L)}
    dims=Counter(); hist=Counter(); missing=[]; hits=[]; witnesses={}; excluded=0
    complete=True
    for m in combinations_with_replacement(range(1,1<<L),3):
        if m>tuple(sorted(R[x] for x in m)): continue
        if time.monotonic()-start>252:
            complete=False; break
        mask=sum(x<<(L*j) for j,x in enumerate(m))
        if any(not mask&h for h in HS):
            excluded+=1; continue
        A,E=cone(k,raw,[g for j,g in enumerate(G) if not (mask>>j&1)])
        re=rank(E); rg=rank([*E,*G])
        if rg-re!=mask.bit_count():
            excluded+=1; continue
        d=k-rg; dims[d]+=1
        if d!=2: continue
        x=unit_slack(k,A,E)
        if x is None:
            missing.append(m); continue
        g=tuple(dot(h,x) for h in G)
        assert all(dot(h,g)>0 for h in H) and all((v>0)==bool(mask>>j&1) for j,v in enumerate(g))
        t=tuple(tuple(dot(h,x) for h in u) for u in T)
        h1=count(t); h2=count(scale(t,2))
        hist[h1,h2]+=1
        witnesses.setdefault((h1,h2),(m,t))
        if h1<=3:
            hits.append((m,t,list(tabs(*t)),h2,count(scale(t,3)),x))
    print("rank",n,"Horn normals",len(H),"complete",complete,"strict orbits by actual fiber dimension",
          sorted(dims.items()),"excluded",excluded,flush=True)
    print("unit-slack minimal interior generator: (H1,H2) histogram",sorted(hist.items()),
          "d2 supports without a unit-slack solution",missing,"H1<=3",hits,flush=True)
    print("example per histogram entry",witnesses,"elapsed",round(time.monotonic()-start,2),flush=True)
```
