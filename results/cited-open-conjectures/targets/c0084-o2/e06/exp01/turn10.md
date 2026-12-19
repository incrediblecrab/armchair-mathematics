```python
import ctypes as C, ctypes.util, time
from functools import lru_cache

def mv(M,p):
    a,b,c,d=M; x,y=p
    return a*x+b*y,c*x+d*y
def mm(M,N):
    a,b,c,d=M; e,f,g,h=N
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
Id=(1,0,0,1); s1=(-1,0,3,1); s2=(1,1,0,-1); st=(1,0,-3,-1)
F=[Id]
for m in F:
    for s in (s1,s2):
        v=mm(m,s)
        if v not in F: F.append(v)
inv=[next(v for v in F if mm(v,u)==Id) for u in F]
mr=[[F.index(mm(m,s)) for m in F] for s in (st,s1,s2)]
D=[mv(m,(0,1)) for m in F]
H=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
H+=tuple((-a,-b) for a,b in H)
A=(2,3,2,2,3,3)*2; B=(1,2,1,1,2,2)*2
def step(w,i):
    a,b,f=w; x,y=D[f] if not i else (0,0)
    return a+x,b+y,mr[i][f]
def length(w):
    a,b,f=w; c,d=mv(F[f],(1,1))
    return sum(abs((i*(7*a+c)+j*(7*b+d))//7) for i,j in H[:6])
@lru_cache(None)
def supp(w):
    if w==(0,0,0): return ((0,)*12,)+(None,)*11
    i=next(i for i in (1,2,0) if length(step(w,i))<length(w))
    P=supp(step(w,i)); out=[]
    for f,X in enumerate(P):
        k=mr[i][f]; Y=P[k]
        if Y and not i:
            a,b=D[k]; Y=tuple(c+i*a+j*b for c,(i,j) in zip(Y,H))
        out.append(tuple(map(max,X,Y)) if X and Y else X or Y)
    return tuple(out)
refs=[]
for alpha in H[:6]:
    u,v=alpha
    for c in {mv(M,p) for M in F for p in ((2,-3),(-1,2))}:
        i,j=c; r=(1-i*u,-i*v,-j*u,1-j*v)
        if r in F and i*u+j*v==2:
            refs.append((alpha,c,r)); break
assert len(refs)==6

lib=C.CDLL(ctypes.util.find_library("isl")); ptr=C.c_void_p
def bind(n,R,*args):
    f=getattr(lib,"isl_"+n); f.restype=R; f.argtypes=list(args); return f
def op(n,k=1,R=ptr): return bind(n,R,*([ptr]*k))
ctx=op("ctx_alloc",0)()
read=bind("set_read_from_str",ptr,ptr,C.c_char_p); rp=bind("pw_aff_read_from_str",ptr,ptr,C.c_char_p)
rm=bind("map_read_from_str",ptr,ptr,C.c_char_p)
dm=bind("set_dim_min",ptr,ptr,C.c_int); dx=bind("set_dim_max",ptr,ptr,C.c_int)
add=op("pw_aff_add",2); sub=op("pw_aff_sub",2); ua=op("pw_aff_union_add",2); co=op("pw_aff_coalesce")
eq=op("pw_aff_eq_set",2); pf=op("pw_aff_free")
cp=op("set_copy"); cps=op("pw_aff_copy"); mc=op("map_copy")
empty=op("set_is_empty",R=C.c_int); inter=op("set_intersect",2); minus=op("set_subtract",2)
union=op("set_union",2); sc=op("set_coalesce"); sf=op("set_free"); mf=op("map_free")
nc=op("set_n_basic_set",R=C.c_int); apply=op("set_apply",2); ir=op("map_intersect_range",2)
move=bind("set_move_dims",ptr,ptr,C.c_int,C.c_uint,C.c_int,C.c_uint,C.c_uint)
def lin(items,c=0): return str(c)+''.join(('%+d'%v)+name for v,name in items if v)
def sets(s): 
    a=read(ctx,s.encode()); assert a,s
    return a
def e(S):
    v=empty(S); assert v>=0
    return bool(v)
def solve(g,f,n0,m0,an,am):
    start=time.monotonic()
    p=mv(g,(n0,m0)); w=(*p,f); P=supp(w)
    common=["n>=0" if an else "n=0","m>=0" if am else "m=0"]
    head="[n,m,p,q] -> "
    def cond(R,c):
        if R is None: return ["0=1"]
        x,y=c
        return [lin([(i,"p"),(j,"q"),(i*x+j*y,"k"),(-an*u,"n"),(-am*v,"m")],-z)+"<=0" for (i,j),u,v,z in zip(H,A,B,R)]
    def pa(v,d):
        a=rp(ctx,(head+"{ [("+v+")] : "+d+" }").encode()); assert a
        return a
    def as_set(z):
        return move(z,3,0,1,2,2)
    blank="[n,m]->{[p,q]:false}"
    Z=[]; Pos=[]; arrows={}
    for h in range(12):
        allcond=common+cond(P[h],(0,0))
        I=as_set(sets(head+"{ : "+" and ".join(allcond)+" }"))
        Z0=sets(blank)
        for j in range(12):
            a,b,c,d=inv[j]
            d0=" and ".join(allcond+[lin([(a,"p"),(b,"q")])+">=0",lin([(c,"p"),(d,"q")])+">=0"])
            deg=pa("0",d0); one=pa("1",d0)
            for _,dr,r in refs:
                hh=F.index(mm(r,F[h]))
                line=sets(head+"{ [k] : "+d0+" and "+" and ".join(cond(P[hh],dr))+" }")
                cnt=add(sub(dx(cp(line),0),dm(line,0)),cps(one))
                deg=co(ua(deg,cnt)); assert deg
            top=pa(lin([(10*an,"n"),(6*am,"m")],length(w)),d0)
            z=as_set(sc(eq(deg,top))); assert z
            Z0=union(Z0,z); pf(one)
        Z0=sc(Z0); Z.append(Z0)
        Pos.append(sc(minus(I,cp(Z0))))
        for (u,v),(cx,cy),r in refs:
            a,b,c,d=r; X,Y=mv(F[h],(1,1))
            side=lin([(7*u,"p"),(7*v,"q"),(-7,"k")],u*X+v*Y)
            body=f"x={a}p+{b}q+{cx}k and y={c}p+{d}q+{cy}k and ((k<=0 and {side}<0) or (k>=1 and {side}>0))"
            raw="[n,m]->{[p,q]->[x,y]:exists k: "+body+"}"
            arr=rm(ctx,raw.encode()); assert arr,raw
            arrows[h,F.index(mm(r,F[h]))]=arr
        print("degree fiber",h,"zero,positive pieces",nc(Z0),nc(Pos[-1]),"elapsed",round(time.monotonic()-start,1),flush=True)
    # U = zeros not reached by descending one reflection from a positive.
    U=[cp(z) for z in Z]
    for (h,k),arr in arrows.items():
        if e(U[k]) or e(Pos[h]): continue
        targets=sc(apply(cp(Pos[h]),ir(mc(arr),cp(U[k]))))
        U[k]=sc(minus(U[k],targets)); assert U[k]
    V=[sc(minus(cp(z),cp(u))) for z,u in zip(Z,U)]
    print("detected-zero finite parts, pieces:",[(h,nc(s)) for h,s in enumerate(V) if not e(s)],"elapsed",round(time.monotonic()-start,1),flush=True)
    bad=0
    for (h,k),arr in arrows.items():
        if not e(U[k]) and not e(V[h]):
            miss=apply(cp(V[h]),ir(mc(arr),cp(U[k])))
            if not e(miss):
                bad+=1
                show=bind("set_to_str",C.c_char_p,ptr)
                print("possible violation; exact (n,m,x) set:",h,k,show(miss)[:2500],flush=True)
            sf(miss)
        mf(arr)
    print("unbounded family",g,f,(n0,m0),(an,am),"descending V -> U reflection pairs:",bad,"seconds",round(time.monotonic()-start,1),flush=True)
    for s in Z+Pos+U+V: sf(s)
solve(tuple(-i for i in s2),F.index((-1,0,0,-1)),3,1,1,0)
```
