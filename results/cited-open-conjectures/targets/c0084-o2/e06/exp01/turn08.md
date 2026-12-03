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
def support(w):
    if w==(0,0,0): return ((0,)*12,)+(None,)*11
    i=next(i for i in (1,2,0) if length(step(w,i))<length(w))
    P=support(step(w,i)); out=[]
    for f,X in enumerate(P):
        k=mr[i][f]; Y=P[k]
        if Y and not i:
            a,b=D[k]; Y=tuple(c+i*a+j*b for c,(i,j) in zip(Y,H))
        out.append(tuple(map(max,X,Y)) if X and Y else X or Y)
    return tuple(out)
off=[0,0]; max_empty=-1; signedlen=set()
for n in range(4):
    for m in range(4):
        for g in F:
            for f in range(12):
                w=(*mv(g,(n,m)),f)
                signedlen.add(length(w)-10*n-6*m)
                for R in support(w):
                    if R is None:
                        max_empty=max(max_empty,min(2*n+m,3*n+2*m))
                        assert n<3 and m<3
                    else:
                        for z,u,v in zip(R,A,B):
                            k=u-2
                            off[k]=max(off[k],n*u+m*v-z)
print("uniform inward offsets short,long:",off,"largest min support with empty fiber:",max_empty,"length offsets:",sorted(signedlen),flush=True)

lib=C.CDLL(ctypes.util.find_library("isl")); ptr=C.c_void_p
def bind(n,R,*args):
    f=getattr(lib,"isl_"+n); f.restype=R; f.argtypes=list(args); return f
def op(n,k=1,R=ptr): return bind(n,R,*([ptr]*k))
ctx=op("ctx_alloc",0)()
read=bind("set_read_from_str",ptr,ptr,C.c_char_p); rp=bind("pw_aff_read_from_str",ptr,ptr,C.c_char_p)
dm=bind("set_dim_min",ptr,ptr,C.c_int); dx=bind("set_dim_max",ptr,ptr,C.c_int)
add=op("pw_aff_add",2); sub=op("pw_aff_sub",2); co=op("pw_aff_coalesce"); le=op("pw_aff_le_set",2)
cp=op("set_copy"); cps=op("pw_aff_copy"); empty=op("set_is_empty",R=C.c_int); inter=op("set_intersect",2)
def aff(val,cond): return rp(ctx,("[n,m,a,b]->{ [("+val+")] : "+cond+" }").encode())
lo=max(*off,max_empty+1)
dom=f"n>=0 and m>=0 and a>=0 and b>=0 and 2n+m-2a-b>={lo} and 3n+2m-3a-2b>={lo}"
deg=aff("0",dom); one=aff("1",dom); start=time.monotonic()
refs=set()
for v in F:
    for c in ((2,-3),(-1,2)):
        u=mv(v,c)
        if u<(0,0): u=tuple(-i for i in u)
        refs.add(u)
for x,y in sorted(refs):
    inequalities=[f"{i}a + {j}b + {i*x+j*y}k <= {u}n + {v}m - {off[u-2]}" for (i,j),u,v in zip(H,A,B)]
    line=read(ctx,("[n,m,a,b]->{[k]:"+dom+" and "+" and ".join(inequalities)+"}").encode())
    assert line
    cnt=add(sub(dx(cp(line),0),dm(line,0)),cps(one))
    deg=co(add(deg,cnt)); assert deg
print("degree minorant piece count:",op("pw_aff_n_piece",R=C.c_int)(deg),flush=True)
bad=le(deg,aff(f"10n+6m+{max(signedlen)}",dom))
assert bad
for k in range(lo,70):
    restrict=read(ctx,f"[n,m,a,b]->{{:2n+m-2a-b>={k} and 3n+2m-3a-2b>={k}}}".encode())
    test=inter(cp(bad),restrict); res=empty(test); op("set_free")(test)
    assert res>=0
    if res==1:
        print("unbounded certificate: every source with both dominant support gaps >=",k,"has strictly positive defect; all zeros in width",k-1,"boundary strips.")
        print("seconds",round(time.monotonic()-start,1)); break
else: print("no strip certificate with tested width")
```
