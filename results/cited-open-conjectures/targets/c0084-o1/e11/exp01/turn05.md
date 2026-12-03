```python
import ctypes as C, ctypes.util, time, hashlib
from functools import lru_cache

I=(1,0,0,1); A=(-1,0,3,1); B=(1,1,0,-1); O=(1,0,-3,-1)
def mv(H,u):
    a,b,c,d=H; x,y=u
    return a*x+b*y,c*x+d*y
def mm(H,K):
    a,b,c,d=H; e,f,g,h=K
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def inv(H):
    a,b,c,d=H; t=a*d-b*c
    return d*t,-b*t,-c*t,a*t
F=[I]
for H in F:
    for G in (A,B):
        K=mm(H,G)
        if K not in F: F.append(K)
fi={H:i for i,H in enumerate(F)}
mt=[[fi[mm(H,K)] for K in F] for H in F]
gen=((0,1,fi[O]),(0,0,fi[A]),(0,0,fi[B]))
def step(u,s):
    x,y,h=u; c,d,j=gen[s]; c,d=mv(F[h],(c,d))
    return x+c,y+d,mt[h][j]
def top(p,h,a,b):
    c,d=mv(F[h],(1,1))
    return (*mv(F[p],(a+int(c<0),b+int(d<0))),mt[p][h])
R=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
def leng(u):
    x,y,j=u; c,d=mv(F[j],(1,1))
    return sum(abs(i*x+k*y+(i*c+k*d)//12) for i,k in R)
def dual(n,H):
    a,b=n; A,B,C,D=H
    return a*A+b*C,a*B+b*D
ns=sorted({dual(n,H) for n in ((2,1),(3,2)) for H in F})
D=tuple(tuple(max(dual(n,H)[i] for H in F) for n in ns) for i in (0,1))
@lru_cache(None)
def supp(w):
    if w==(0,0,0): return ((0,)*12,)+(None,)*11
    s=next(s for s in range(3) if leng(step(w,s))<leng(w))
    old=supp(step(w,s)); G=gen[s]; out=[]
    for h in range(12):
        k=mt[h][G[2]]; X,Y=mv(F[k],G[:2]); u,v=old[h],old[k]
        if v is not None: v=tuple(t+i*X+j*Y for (i,j),t in zip(ns,v))
        out.append(v if u is None else u if v is None else tuple(map(max,u,v)))
    return tuple(out)
dirs={}
for H in F:
    for G,v in ((A,(2,-3)),(B,(-1,2))):
        S=fi[mm(mm(H,G),inv(H))]; V=mv(H,v)
        if next(a for a in V if a)<0: V=tuple(-a for a in V)
        dirs[S]=V
dirs=sorted(dirs.items())
print("families:",dirs,flush=True)

lib=C.CDLL(ctypes.util.find_library("isl")); ptr=C.c_void_p
def fn(n,ret,*args):
    f=getattr(lib,"isl_"+n); f.restype=ret; f.argtypes=args; return f
ctx=fn("ctx_alloc",ptr)()
def api(n,ret,types,*args):
    r=fn(n,ret,*types)(*args)
    if ret==ptr: assert r,n
    return r
def op(n,*args): return api(n,ptr,[ptr]*len(args),*args)
def count(n,v): return api(n,C.c_int,[ptr],v)
def free(n,x): fn(n+"_free",ptr,ptr)(x)
def read(n,text): return api(n+"_read_from_str",ptr,[ptr,C.c_char_p],ctx,text.encode())
def cop(n,x): return op(n+"_copy",x)
def eq(z,Z): return op("pw_aff_eq_set",z,Z)
def ps(z): return op("pw_aff_coalesce",z)
def coal(z): return op("set_coalesce",z)
def astr(z):
    p=api("set_to_str",ptr,[ptr],z)
    s=C.string_at(p).decode()
    libc=C.CDLL(None); libc.free.argtypes=[ptr]; libc.free(p)
    return s
def lin(v):
    terms=[str(v[0])]+[f"{a}{s}" for a,s in zip(v[1:],"abcd") if a]
    return "("+"+".join(terms).replace("+-","-")+")"
def expr(txt): return read("pw_aff","{ [a,b,c,d] -> [("+txt+")] }")
def fullset(guard): return read("set","{ [a,b,c,d] : "+guard+" }")
def restrict(z,Y): return op("pw_aff_intersect_domain",z,cop("set",Y))
def aff(txt,Y): return restrict(expr(txt),Y)
def conj(Y,Z): return op("set_intersect",Y,Z)
def pwmin(terms,Y):
    zz=None
    for v,n in terms:
        a=lin(v)
        z=aff(a if n==1 else f"floord({a},{n})",Y)
        zz=z if zz is None else op("pw_aff_min",zz,z)
    return ps(zz)

# Chart for w: a,b are tail increments over capped base i,j.
# Chart for x: c,d are its two nonnegative chamber coordinates.
def regular(p,h,i,j,r,g,show=False):
    w=top(p,h,i,j); T=supp(w); X,Y,H=top(r,g,0,0)
    tau=int(i==2); sig=int(j==2)
    guard=["a>=0" if tau else "a=0","b>=0" if sig else "b=0","c>=0","d>=0"]
    def slacks(Tk):
        return [(t-n*X-m*Y, d0*tau,d1*sig,-U,-V)
                for (n,m),t,d0,d1,(U,V) in zip(ns,Tk,*D,[dual(n,F[r]) for n in ns])]
    if T[H] is None: return fullset("0=1"),0,()
    Y0=fullset(" and ".join(guard+[lin(v)+">=0" for v in slacks(T[H])]))
    Z=aff("0",Y0); total=cop("pw_aff",Z); pieces=[]
    for s,(dx,dy) in dirs:
        Tk=T[mt[s][H]]
        if Tk is None:
            pieces.append(0); continue
        vs=slacks(Tk); d=[u*dx+v*dy for u,v in ns]
        K=conj(cop("set",Y0),fullset(" and ".join(lin(v)+">=0" for v,t in zip(vs,d) if not t)))
        if count("set_is_empty",K):
            free("set",K); pieces.append(0); continue
        U=pwmin([(v,t) for v,t in zip(vs,d) if t>0],K)
        V=pwmin([(v,-t) for v,t in zip(vs,d) if t<0],K)
        n=op("pw_aff_add",op("pw_aff_add",U,V),aff("1",K)); free("set",K)
        n=ps(op("pw_aff_union_max",n,cop("pw_aff",Z)))
        pieces.append(count("pw_aff_n_piece",n))
        total=ps(op("pw_aff_add",total,n))
        if show: print("direction:",s,"pieces:",pieces[-1],"sum pieces:",count("pw_aff_n_piece",total),flush=True)
    totalpieces=count("pw_aff_n_piece",total)
    Q=coal(eq(total,aff(lin((leng(w),10*tau,6*sig,0,0)),Y0)))
    free("pw_aff",Z); free("set",Y0)
    return Q,totalpieces,pieces

# Time unbounded regular-set elimination before deciding how to batch all
# obstruction queries. Print actual sets, so empty and nonempty computations
# can both be inspected independently.
for idx,(p,h,i,j,r,g) in enumerate(((0,0,2,2,0,0),(0,0,2,2,4,8),(5,7,2,2,3,6),
                                     (11,11,0,2,6,9),(3,5,2,0,1,2),(4,7,1,1,0,0))):
    st=time.monotonic(); Q,n,pcs=regular(p,h,i,j,r,g,idx==0)
    text=astr(Q)
    print("config:",(p,h,i,j,r,g),"sum pieces:",n,"individual:",pcs,
          "regular basic sets:",count("set_n_basic_set",Q),"seconds:",round(time.monotonic()-st,3),
          "set:",text[:3000],flush=True)
    free("set",Q)
```
