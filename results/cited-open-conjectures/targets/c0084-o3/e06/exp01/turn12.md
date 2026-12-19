```python
import ctypes as C, ctypes.util, time, multiprocessing as mp
from functools import lru_cache
from itertools import product
import numpy as np

E=(1,0,0,1,0,0)
S=((1,0,-3,-1,0,1),(-1,0,3,1,0,0),(1,1,0,-1,0,0))
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
vs=((2,-3),(-1,2),(-1,3),(1,0),(1,-1),(0,1))
N=roots+tuple((-p,-q) for p,q in roots)
def mul(g,h):
    a,b,c,d,p,q=g; A,B,C,D,P,Q=h
    return (a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D,a*P+b*Q+p,c*P+d*Q+q)
def inv(g):
    a,b,c,d,p,q=g; z=a*d-b*c
    return (d*z,-b*z,-c*z,a*z,(-d*p+b*q)*z,(c*p-a*q)*z)
def tr(a,b): return (1,0,0,1,a,b)
F=[E]
for f in F:
    for s in S[1:]:
        h=mul(f,s)
        if h not in F: F.append(h)
fi={f[:4]:k for k,f in enumerate(F)}
rm=[(1-p*a,-p*b,-q*a,1-q*b,0,0) for (a,b),(p,q) in zip(roots,vs)]
dest=[[fi[mul(r,f)[:4]] for r in rm] for f in F]
slopes=[[max(a*f[i]+b*f[i+2] for f in F) for a,b in N] for i in (0,1)]
def top(A,B,i,j): return mul(F[i],mul(tr(A,B),F[j]))
def cases(A,B):
    bytop={top(A,B,i,j):(i,j) for i,j in product(range(12),repeat=2)
           if min(12*A+sum(F[j][:2]),12*B+sum(F[j][2:4]))>0}
    out=[]
    for w,(i,j) in bytop.items():
        I,J=bytop[inv(w)]
        assert inv(top(A+(A==3),B+(B==3),i,j))==top(A+(A==3),B+(B==3),I,J)
        if (i,j)<=(I,J): out.append((A,B,i,j,1+((i,j)!=(I,J))))
    return sorted(out)

G=[E]; ids={E:0}; ll=[0]; parents=[None]
for u,g in enumerate(G):
    if ll[u]>=54: break
    for j,s in enumerate(S):
        h=mul(g,s)
        if h not in ids:
            ids[h]=len(G); G.append(h); ll.append(ll[u]+1); parents.append((u,j))
R=[[ids.get(mul(g,s),-1) for s in S] for g in G]
HD=np.full((len(G),12,12),-30000,dtype=np.int32); HD[0,0,:]=0
down=[()]
for v in range(1,len(G)):
    u,j=parents[v]; D=(u,)+tuple(R[k][j] for k in down[u]); down.append(D)
    HD[v]=HD[[k for k in D if ll[k]+1==ll[v]]].max(axis=0)
    *m,p,q=G[v]; k=fi[tuple(m)]
    HD[v,k]=np.maximum(HD[v,k],[a*p+b*q for a,b in N])

P=C.c_void_p; L=C.CDLL(ctypes.util.find_library("isl"))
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
def empty(v):
    n=fn("set_is_empty",C.c_int,(P,))(v)
    if n<0: raise RuntimeError("emptiness")
    return n==1
def ext(v,mode):
    r=fn("map_dim_"+mode,P,(P,C.c_int))(v,0)
    if not r: raise RuntimeError(mode)
    return r
def lin(*terms): return "+".join(f"{n}*{var}" for n,var in terms if n) or "0"

def solve(case):
    A,B,ii,jj,weight=case
    axis=int(B==3); assert (A==3) != (B==3)
    v=ids[top(A,B,ii,jj)]; H=HD[v].tolist(); assert np.min(HD[v])>-30000
    ctx=ptr("ctx_alloc")
    def read(kind,s):
        v=fn(kind+"_read_from_str",P,(P,C.c_char_p))(ctx,s.encode())
        if not v: raise ValueError(s)
        return v
    def sub(a,b): return coal("set",ptr("set_subtract",a,b))
    xyz="[t,p,q]"
    def sr(s): return read("set",f"{{ {xyz} : {s} }}")
    def poly(m,i=None):
        out=["t>=0"]
        for (c,d),h,s in zip(N,H[m],slopes[axis]):
            k=0 if i is None else c*vs[i][0]+d*vs[i][1]
            out.append(lin((c,"p"),(d,"q"),(k,"k"),(-s,"t"))+f"<={h}")
        return " and ".join(out)
    pol=[poly(m) for m in range(12)]
    Is=[sr(x) for x in pol]; zeros=[None]*12; pos=[None]*12
    seen={}
    for m in range(12):
        sig=tuple(tuple(H[k]) for k in [m]+dest[m])
        if sig in seen:
            k=seen[sig];zeros[m]=cp("set",zeros[k]);pos[m]=cp("set",pos[k]);continue
        seen[sig]=m
        def aff(x): return read("pw_aff",f"{{ {xyz} -> [({x})] : {pol[m]} }}")
        Z=aff("0"); D=aff(f"-{ll[v]}-{(10,6)[axis]}*t")
        for i,k in enumerate(dest[m]):
            M=read("map",f"{{ {xyz}->[k] : {poly(k,i)} }}")
            M=ptr("map_intersect_domain",M,cp("set",Is[m]))
            n=ptr("pw_aff_sub",ext(cp("map",M),"max"),ext(M,"min"))
            n=ptr("pw_aff_add_constant_val",n,read("val","1"))
            n=ptr("pw_aff_union_add",n,cp("pw_aff",Z))
            D=coal("pw_aff",ptr("pw_aff_add",D,n))
        free("pw_aff",Z)
        zeros[m]=coal("set",ptr("pw_aff_zero_set",D))
        pos[m]=sub(cp("set",Is[m]),cp("set",zeros[m]))
    def pre(m,targets,base):
        R=sr("false"); r,s,t,u=F[m][:4]
        if empty(base): return R
        for i,((c,d),(v,h)) in enumerate(zip(roots,vs)):
            other=targets[dest[m][i]]
            if empty(other): continue
            delta=c*(r+s)+d*(t+u); assert 0<abs(delta)<12
            K=lin((c,"p"),(d,"q"),(1,"k"))
            ups=f"(({K}>=1 and k>={int(delta>0)}) or ({K}<=0 and k<={-int(delta<0)}))"
            form=(f"{{ {xyz}->[T,P,Q] : exists k : T=t and "
                  f"P={lin((1,'p'),(v,'k'))} and Q={lin((1,'q'),(h,'k'))} and {ups} }}")
            rel=ptr("map_intersect_domain",read("map",form),cp("set",base))
            rel=ptr("map_intersect_range",rel,cp("set",other))
            R=ptr("set_union",R,ptr("map_domain",rel))
        return coal("set",R)
    det=[pre(m,pos,zeros[m]) for m in range(12)]
    detected=any(not empty(d) for d in det)
    if detected:
        for m in range(12):
            safe=sub(cp("set",zeros[m]),cp("set",det[m]))
            bad=pre(m,det,safe)
            if not empty(bad):
                b=ptr("set_sample_point",bad)
                raw=fn("point_to_str",P,(P,))(b)
                raise AssertionError(("SAT",case,m,C.string_at(raw)))
            free("set",bad);free("set",safe)
    for z in Is+pos+zeros+det: free("set",z)
    fn("ctx_free",None,(P,))(ctx)
    return detected

def batch():
    start=time.monotonic()
    for pair in [(3,0),(0,3),(3,1),(3,2),(1,3),(2,3)]:
        tasks=cases(*pair); W=D=0
        for idx,c in enumerate(tasks):
            d=solve(c); W+=c[-1]; D+=d*c[-1]
            if (idx+1)%10==0 or idx+1==len(tasks):
                print("UNSAT",pair,"reps",idx+1,"of",len(tasks),"weighted",W,
                      "with detectors",D,"seconds",round(time.monotonic()-start,1),flush=True)
p=mp.Process(target=batch);p.start();p.join(283)
if p.is_alive(): p.terminate();p.join();print("Time limit; only printed prefixes count.")
else: print("worker exit",p.exitcode)
```
