```python
import ctypes as C, ctypes.util, time, multiprocessing as mp
from itertools import product
from functools import lru_cache

E=(1,0,0,1,0,0)
S=((1,0,-3,-1,0,1),(-1,0,3,1,0,0),(1,1,0,-1,0,0))
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
vs=((2,-3),(-1,2),(-1,3),(1,0),(1,-1),(0,1))
N=roots+tuple((-a,-b) for a,b in roots)
def mul(g,h):
    a,b,c,d,p,q=g; A,B,C,D,P,Q=h
    return (a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D,a*P+b*Q+p,c*P+d*Q+q)
def tr(a,b): return (1,0,0,1,a,b)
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
orbit={(f[0],f[2]) for f in F}
slope=[max(a*p+b*q for p,q in orbit) for a,b in N]
def top(t): return mul(S[1],mul(tr(3+t,1),S[2]))
assert top(1)==(-1,-1,3,2,-4,13)
seeds=interval(top(0))
H=[[max(a*z[4]+b*z[5] for z in seeds if z[:4]==f[:4]) for a,b in N] for f in F]
def verify(t):
    I=interval(top(t))
    B=[[h+t*s for h,s in zip(row,slope)] for row in H]
    count=0
    for m in range(12):
        row=B[m]
        for p in range(-row[6],row[0]+1):
            for q in range(-row[7],row[1]+1):
                inside=all(a*p+b*q<=h for (a,b),h in zip(N,row))
                assert inside==(F[m][:4]+(p,q) in I)
                count+=inside
    return count
print("family s1 t_(3+t,1) s2; polygon seed/additions:",[verify(t) for t in range(3)],flush=True)

def query():
    start=time.monotonic()
    P=C.c_void_p; L=C.CDLL(ctypes.util.find_library("isl"))
    @lru_cache(None)
    def fn(name,out,args):
        f=getattr(L,"isl_"+name); f.restype=out;f.argtypes=list(args);return f
    def ptr(name,*args):
        r=fn(name,P,(P,)*len(args))(*args)
        if not r: raise RuntimeError(name)
        return r
    ctx=ptr("ctx_alloc")
    def read(kind,s):
        r=fn(kind+"_read_from_str",P,(P,C.c_char_p))(ctx,s.encode())
        if not r: raise ValueError(s)
        return r
    def cp(kind,v): return ptr(kind+"_copy",v)
    def coal(kind,v): return ptr(kind+"_coalesce",v)
    def num(name,v): return fn(name,C.c_int,(P,))(v)
    def extrem(v,what):
        p=fn("map_dim_"+what,P,(P,C.c_int))(v,0)
        if not p: raise RuntimeError(what)
        return p
    def tm(): return round(time.monotonic()-start,2)
    def lin(*terms):
        return " + ".join(f"{n}*{var}" for n,var in terms if n) or "0"
    def poly(m,i=None):
        out=["t>=0"]
        for (a,b),h,s in zip(N,H[m],slope):
            k=0 if i is None else a*vs[i][0]+b*vs[i][1]
            out.append(lin((a,"p"),(b,"q"),(k,"k"),(-s,"t"))+f" <= {h}")
        return " and ".join(out)
    xyz="[t,p,q]"
    Is=[read("set",f"{{ {xyz} : {poly(m)} }}") for m in range(12)]
    zeros=[]; pos=[]
    # Restrict the full degree computation to one base Weyl chamber at
    # a time; the union over chambers has no restriction on x or corank.
    for m,f in enumerate(F):
        Z=read("set","{ [t,p,q] : false }")
        for a,b,c,d,_,_ in F:
            chamber=lin((12*a,"p"),(12*b,"q"))+f" >= {1-a*(f[0]+f[1])-b*(f[2]+f[3])}"
            chamber+=" and "+lin((12*c,"p"),(12*d,"q"))+f" >= {1-c*(f[0]+f[1])-d*(f[2]+f[3])}"
            condition=poly(m)+" and "+chamber
            domain=read("set",f"{{ {xyz} : {condition} }}")
            def aff(expr):
                return read("pw_aff",f"{{ {xyz} -> [({expr})] : {condition} }}")
            degree=aff("-36-10*t")
            for i in range(6):
                M=read("map",f"{{ {xyz} -> [k] : {poly(dest[m][i],i)} }}")
                M=ptr("map_intersect_domain",M,cp("set",domain))
                hi=extrem(cp("map",M),"max");lo=extrem(M,"min")
                D=ptr("pw_aff_sub",hi,lo)
                D=ptr("pw_aff_add_constant_val",D,read("val","1"))
                D=ptr("pw_aff_union_add",D,aff("0"))
                degree=coal("pw_aff",ptr("pw_aff_add",degree,D))
            z=ptr("pw_aff_zero_set",degree)
            Z=coal("set",ptr("set_union",Z,z))
            ptrfree=fn("set_free",P,(P,));ptrfree(domain)
        zeros.append(Z)
        pos.append(coal("set",ptr("set_subtract",cp("set",Is[m]),cp("set",Z))))
        print("orientation",m,"zero pieces",num("set_n_basic_set",Z),"time",tm(),flush=True)
    # Preimage under an arbitrary upward reflection, not just a cover.
    def preimage(m,targets,base):
        R=read("set","{ [t,p,q] : false }")
        a0,b0,c0,d0,_,_=F[m]
        for i,((a,b),(u,v)) in enumerate(zip(roots,vs)):
            delta=a*(a0+b0)+b*(c0+d0)
            assert 0<abs(delta)<12
            K=lin((a,"p"),(b,"q"),(1,"k"))
            ups=f"(({K}>=1 and k>={int(delta>0)}) or ({K}<=0 and k<={-int(delta<0)}))"
            st=f"{{ {xyz} -> [t1,p1,q1] : exists k : t1=t and p1=p+{u}*k and q1=q+{v}*k and {ups} }}"
            rel=ptr("map_intersect_domain",read("map",st),cp("set",base))
            rel=ptr("map_intersect_range",rel,cp("set",targets[dest[m][i]]))
            R=coal("set",ptr("set_union",R,ptr("map_domain",rel)))
        return R
    bad=[preimage(m,pos,zeros[m]) for m in range(12)]
    print("detected zero sets", [num("set_n_basic_set",z) for z in bad],tm(),flush=True)
    for m in range(12):
        safe=coal("set",ptr("set_subtract",cp("set",zeros[m]),cp("set",bad[m])))
        failure=preimage(m,bad,safe)
        empty=num("set_is_empty",failure)
        print("orientation",m,"unbounded failing-base query empty:",empty,"time",tm(),flush=True)
        if empty!=1:
            sample=ptr("set_sample_point",failure)
            raw=fn("point_to_str",P,(P,))(sample)
            print("candidate [t,p,q]",C.string_at(raw).decode(),flush=True)
            return
    print("UNSAT for the whole near-miss top ray, all bases and coranks",flush=True)

p=mp.Process(target=query);p.start();p.join(265)
if p.is_alive():
    p.terminate();p.join();print("query timed out; no unsatisfiability inference")
else: print("worker exit",p.exitcode)
``
