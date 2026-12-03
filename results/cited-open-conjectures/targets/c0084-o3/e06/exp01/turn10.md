```python
import ctypes as C, ctypes.util, time, multiprocessing as mp
from functools import lru_cache
from itertools import product

E=(1,0,0,1,0,0)
S=((1,0,-3,-1,0,1),(-1,0,3,1,0,0),(1,1,0,-1,0,0))
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
vs=((2,-3),(-1,2),(-1,3),(1,0),(1,-1),(0,1))
N=roots+tuple((-a,-b) for a,b in roots)
def mul(g,h):
    a,b,c,d,p,q=g; A,B,C,D,P,Q=h
    return (a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D,a*P+b*Q+p,c*P+d*Q+q)
def tr(a,b): return (1,0,0,1,a,b)
@lru_cache(None)
def length(h):
    a,b,c,d,p,q=h
    return sum(abs((i*(a+b+12*p)+j*(c+d+12*q))//12) for i,j in roots)
def interval(w):
    g=w; word=[]
    while g!=E:
        for i,s in enumerate(S):
            z=mul(g,s)
            if length(z)<length(g):
                g=z;word.append(i);break
        else: raise AssertionError(g)
    I={E}
    for i in word: I|={mul(z,S[i]) for z in I}
    return I
F=[E]
for f in F:
    for s in S[1:]:
        h=mul(f,s)
        if h not in F: F.append(h)
fi={h[:4]:k for k,h in enumerate(F)}
rm=[(1-p*a,-p*b,-q*a,1-q*b,0,0) for (a,b),(p,q) in zip(roots,vs)]
dest=[[fi[mul(r,h)[:4]] for r in rm] for h in F]
slopes=[[max(a*f[i]+b*f[i+2] for f in F) for a,b in N] for i in (0,1)]
P=C.c_void_p
L=C.CDLL(ctypes.util.find_library("isl"))
@lru_cache(None)
def fn(name,out,args):
    f=getattr(L,"isl_"+name); f.restype=out; f.argtypes=list(args); return f
def ptr(name,*args):
    v=fn(name,P,(P,)*len(args))(*args)
    if not v: raise RuntimeError(name)
    return v
def cp(kind,v): return ptr(kind+"_copy",v)
def free(kind,v): fn(kind+"_free",P,(P,))(v)
def coal(kind,v): return ptr(kind+"_coalesce",v)
def num(name,v):
    n=fn(name,C.c_int,(P,))(v)
    if n<0: raise RuntimeError(name)
    return n
def extrem(v,what):
    p=fn("map_dim_"+what,P,(P,C.c_int))(v,0)
    if not p: raise RuntimeError(what)
    return p
def lin(*terms):
    return " + ".join(f"{n}*{var}" for n,var in terms if n) or "0"

def solve(A,B,ii,jj,split=True,verbose=False):
    start=time.monotonic(); ctx=ptr("ctx_alloc")
    def read(kind,s):
        v=fn(kind+"_read_from_str",P,(P,C.c_char_p))(ctx,s.encode())
        if not v: raise ValueError(s)
        return v
    w=mul(F[ii],mul(tr(A,B),F[jj]))
    assert min(12*A+F[jj][0]+F[jj][1],12*B+F[jj][2]+F[jj][3])>0
    I=interval(w); slices=[[z[4:] for z in I if z[:4]==f[:4]] for f in F]
    H=[[max(a*p+b*q for p,q in sl) for a,b in N] for sl in slices]
    slope1=slopes[0] if A==3 else (0,)*12
    slope2=slopes[1] if B==3 else (0,)*12
    dims="a,b,p,q"; xyz=f"[{dims}]"
    def poly(m,i=None):
        out=["a>=0" if A==3 else "a=0","b>=0" if B==3 else "b=0"]
        for (c,d),h,s,t in zip(N,H[m],slope1,slope2):
            k=0 if i is None else c*vs[i][0]+d*vs[i][1]
            out.append(lin((c,"p"),(d,"q"),(k,"k"),(-s,"a"),(-t,"b"))+f" <= {h}")
        return " and ".join(out)
    def setread(s): return read("set",f"{{ {xyz} : {s} }}")
    def union(a,b): return ptr("set_union",a,b)
    def sub(a,b): return coal("set",ptr("set_subtract",a,b))
    Is=[setread(poly(m)) for m in range(12)]
    zeros=[]; pos=[]
    for m,f in enumerate(F):
        Z=setread("false")
        # Optimize each univariate endpoint on its destination polygon
        # only once, then restrict and add on smaller fundamental chambers.
        Ds=[]
        for i in range(6):
            M=read("map",f"{{ {xyz} -> [k] : {poly(dest[m][i],i)} }}")
            M=ptr("map_intersect_domain",M,cp("set",Is[m]))
            D=ptr("pw_aff_sub",extrem(cp("map",M),"max"),extrem(M,"min"))
            D=ptr("pw_aff_add_constant_val",D,read("val","1"))
            Ds.append(D)
        for h in F if split else [None]:
            condition=poly(m)
            if h is not None:
                for c,d in (h[:2],h[2:4]):
                    condition+=" and "+lin((12*c,"p"),(12*d,"q"))+f">={1-c*(f[0]+f[1])-d*(f[2]+f[3])}"
            domain=setread(condition)
            def aff(expr):
                return read("pw_aff",f"{{ {xyz} -> [({expr})] : {condition} }}")
            zero=aff("0"); degree=aff(f"-{length(w)}-10*a-6*b")
            for D in Ds:
                d=ptr("pw_aff_intersect_domain",cp("pw_aff",D),cp("set",domain))
                d=ptr("pw_aff_union_add",d,cp("pw_aff",zero))
                degree=coal("pw_aff",ptr("pw_aff_add",degree,d))
            Z=union(Z,ptr("pw_aff_zero_set",degree))
            free("set",domain);free("pw_aff",zero)
        for D in Ds: free("pw_aff",D)
        Z=coal("set",Z)
        zeros.append(Z); pos.append(sub(cp("set",Is[m]),cp("set",Z)))
        if verbose: print("z",m,num("set_n_basic_set",Z),round(time.monotonic()-start,2),flush=True)
    def preimage(m,targets,base):
        R=setread("false")
        r,s,t,u,_,_=F[m]
        for i,((c,d),(v,h)) in enumerate(zip(roots,vs)):
            if num("set_is_empty",targets[dest[m][i]]): continue
            delta=c*(r+s)+d*(t+u)
            K=lin((c,"p"),(d,"q"),(1,"k"))
            ups=f"(({K}>=1 and k>={int(delta>0)}) or ({K}<=0 and k<={-int(delta<0)}))"
            st=(f"{{ {xyz} -> [A,B,P,Q] : exists k : A=a and B=b and "
                f"P={lin((1,'p'),(v,'k'))} and Q={lin((1,'q'),(h,'k'))} and {ups} }}")
            rel=ptr("map_intersect_domain",read("map",st),cp("set",base))
            rel=ptr("map_intersect_range",rel,cp("set",targets[dest[m][i]]))
            R=union(R,ptr("map_domain",rel))
        return coal("set",R)
    detected=[preimage(m,pos,zeros[m]) for m in range(12)]
    np=sum(num("set_n_basic_set",z) for z in detected)
    for m in range(12):
        safe=sub(cp("set",zeros[m]),cp("set",detected[m]))
        fail=preimage(m,detected,safe)
        if not num("set_is_empty",fail):
            raw=fn("point_to_str",P,(P,))(ptr("set_sample_point",fail))
            raise AssertionError((A,B,ii,jj,m,C.string_at(raw)))
        free("set",fail);free("set",safe)
    for v in Is+zeros+pos+detected: free("set",v)
    fn("ctx_free",None,(P,))(ctx)
    print("UNSAT template", (A,B,ii,jj), "detected pieces",np,"seconds",round(time.monotonic()-start,2),flush=True)

def batch():
    for A,B,i,j,split in [(3,3,1,2,True),(3,3,0,0,True),(3,3,11,0,True),
                            (3,3,3,8,True),(3,1,1,2,False),(1,3,1,2,False)]:
        print("starting",A,B,i,j,split,flush=True)
        solve(A,B,i,j,split,True)
p=mp.Process(target=batch);p.start();p.join(278)
if p.is_alive(): p.terminate();p.join();print("time limit; only printed UNSAT results count")
else: print("worker exit",p.exitcode)
```
