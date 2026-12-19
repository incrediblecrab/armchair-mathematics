```python
import ctypes as C, ctypes.util, time, multiprocessing as mp
from itertools import product
from functools import lru_cache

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
        for D,G in ((int(A==3),0),(0,int(B==3))):
            assert inv(top(A+D,B+G,i,j))==top(A+D,B+G,I,J)
        if (i,j)<=(I,J): out.append((A,B,i,j,int((i,j)!=(I,J))+1))
    return sorted(out)

import numpy as np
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
def num(name,v):
    n=fn(name,C.c_int,(P,))(v)
    if n<0: raise RuntimeError(name)
    return n
def ext(v,mode):
    r=fn("map_dim_"+mode,P,(P,C.c_int))(v,0)
    if not r: raise RuntimeError(mode)
    return r
def lin(*terms): return "+".join(f"{n}*{var}" for n,var in terms if n) or "0"

def solve(case):
    A,B,ii,jj,weight=case
    v=ids[top(A,B,ii,jj)]; H=HD[v].tolist()
    ctx=ptr("ctx_alloc")
    def read(kind,s):
        v=fn(kind+"_read_from_str",P,(P,C.c_char_p))(ctx,s.encode())
        if not v: raise ValueError(s)
        return v
    def sub(a,b): return coal("set",ptr("set_subtract",a,b))
    def empty(x): return num("set_is_empty",x)
    xyz="[a,b,p,q]"
    def sr(s): return read("set",f"{{ {xyz} : {s} }}")
    def poly(m,i=None):
        out=["a>=0" if A==3 else "a=0","b>=0" if B==3 else "b=0"]
        for n,((c,d),h) in enumerate(zip(N,H[m])):
            k=0 if i is None else c*vs[i][0]+d*vs[i][1]
            out.append(lin((c,"p"),(d,"q"),(k,"k"),(-slopes[0][n]*(A==3),"a"),(-slopes[1][n]*(B==3),"b"))+f"<={h}")
        return " and ".join(out)
    pol=[poly(m) for m in range(12)]
    Is=[sr(x) for x in pol]; zeros=[None]*12; pos=[None]*12
    # Coincident orientation polygons for x AND all six destinations
    # give identical degree predicates, even though up-edge tests differ.
    seen={}
    for m in range(12):
        sig=tuple(tuple(H[k]) for k in [m]+dest[m])
        if sig in seen:
            k=seen[sig];zeros[m]=cp("set",zeros[k]);pos[m]=cp("set",pos[k]);continue
        seen[sig]=m
        def aff(x): return read("pw_aff",f"{{ {xyz} -> [({x})] : {pol[m]} }}")
        Z=aff("0"); D=aff(f"-{ll[v]}-10*a-6*b")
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
        for i,((c,d),(v,h)) in enumerate(zip(roots,vs)):
            other=targets[dest[m][i]]
            if empty(other): continue
            delta=c*(r+s)+d*(t+u); K=lin((c,"p"),(d,"q"),(1,"k"))
            ups=f"(({K}>=1 and k>={int(delta>0)}) or ({K}<=0 and k<={-int(delta<0)}))"
            form=(f"{{ {xyz}->[A,B,P,Q] : exists k : A=a and B=b and "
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

sets=[(3,3),(3,0),(3,1),(3,2),(0,3),(1,3),(2,3)]
print("representatives and inverse-weighted totals",
      [(p,len(t:=cases(*p)),sum(c[4] for c in t)) for p in sets],flush=True)

def batch():
    tasks=cases(3,3); start=time.monotonic(); W=D=0
    for idx,case in enumerate(tasks):
        det=solve(case); W+=case[-1]; D+=det*case[-1]
        print("UNSAT",idx,case[2:4],"cumulative templates",W,"with detectors",D,
              "seconds",round(time.monotonic()-start,1),flush=True)
p=mp.Process(target=batch);p.start();p.join(278)
if p.is_alive(): p.terminate();p.join();print("time limit; only completed prefixes count")
else: print("worker exit",p.exitcode)
```
