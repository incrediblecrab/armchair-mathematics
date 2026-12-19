```python
import ctypes as C, ctypes.util, time
from functools import lru_cache
from collections import Counter

def mv(M,p):
    a,b,c,d=M; x,y=p
    return a*x+b*y,c*x+d*y
def mm(M,N):
    a,b,c,d=M; e,f,g,h=N
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def plus(p,q): return tuple(a+b for a,b in zip(p,q))
def neg(p): return tuple(-a for a in p)
Id=(1,0,0,1)
S=((1,0,-3,-1),(-1,0,3,1),(1,1,0,-1))
T=((0,1),(0,0),(0,0))
F=[Id]
for M in F:
    for s in S[1:]:
        if (v:=mm(M,s)) not in F: F.append(v)
inv=[next(v for v in F if mm(v,u)==Id) for u in F]
mr=[[F.index(mm(f,s)) for f in F] for s in S]
ml=[[F.index(mm(s,f)) for f in F] for s in S]
H=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2)); H+=tuple(map(neg,H))
A=(2,3,2,2,3,3)*2; B=(1,2,1,1,2,2)*2
def step(w,i):
    a,b,h=w
    return (*plus((a,b),mv(F[h],T[i])),mr[i][h])
@lru_cache(None)
def length(w):
    a,b,f=w; x,y=mv(F[f],(1,1))
    return sum(abs((i*(7*a+x)+j*(7*b+y))//7) for i,j in H[:6])
@lru_cache(None)
def supp(w):
    if w==(0,0,0): return ((0,)*12,)+(None,)*11
    i=next(i for i in (1,2,0) if length(step(w,i))<length(w))
    P=supp(step(w,i)); out=[]
    for h,X in enumerate(P):
        k=mr[i][h]; Y=P[k]
        if Y and not i:
            a,b=mv(F[k],T[i]); Y=tuple(c+u*a+v*b for c,(u,v) in zip(Y,H))
        out.append(tuple(map(max,X,Y)) if X and Y else X or Y)
    return tuple(out)
refs=[]
for u,v in H[:6]:
    for x,y in {mv(M,c) for M in F for c in ((2,-3),(-1,2))}:
        r=(1-x*u,-x*v,-y*u,1-y*v)
        if r in F and x*u+y*v==2:
            refs.append((u,v,x,y,r)); break
assert len(refs)==6
def word(s):
    w=(0,0,0)
    for i in s: w=step(w,int(i))
    return w
def neighbors(w,x):
    P=supp(w); p,q,h=x; out=[]
    for u,v,c,d,r in refs:
        a,b=mv(r,(p,q)); k=F.index(mm(r,F[h])); R=P[k]
        if R is None: continue
        low=[]; high=[]
        for z,(i,j) in zip(R,H):
            t=i*c+j*d; rem=z-i*a-j*b
            if t>0: high.append(rem//t)
            elif t<0: low.append(-((-rem)//t))
            elif rem<0: break
        else:
            out.extend((a+t*c,b+t*d,k) for t in range(max(low),min(high)+1))
    return out
w=word("12120121201212012121"); x=word("20120121201212")
nb=neighbors(w,x)
up=sorted((y,len(neighbors(w,y))) for y in nb if length(y)>length(x))
assert len(nb)==20 and len(up)==6 and {y for y,d in up if d==21}=={word("201201201201212"),word("212012012012012")}
assert sorted(d for y,d in up)==[20,20,20,20,21,21]
print("polygon/reflection-line control",w,x,len(nb),up,flush=True)

lib=C.CDLL(ctypes.util.find_library("isl")); p=C.c_void_p
def fn(n,R,*args):
    f=getattr(lib,"isl_"+n); f.restype=R; f.argtypes=list(args); return f
def op(n,k=1,R=p): return fn(n,R,*([p]*k))
ctx=op("ctx_alloc",0)()
def reader(name):
    fun=fn(name+"_read_from_str",p,p,C.c_char_p)
    def read(raw):
        a=fun(ctx,raw.encode()); assert a,raw
        return a
    return read
ss=reader("set"); pa=reader("pw_aff"); mp=reader("map")
lo=fn("set_dim_min",p,p,C.c_int); hi=fn("set_dim_max",p,p,C.c_int)
add=op("pw_aff_add",2); sub=op("pw_aff_sub",2); ua=op("pw_aff_union_add",2)
pc=op("pw_aff_coalesce"); eq=op("pw_aff_eq_set",2)
cp=op("set_copy"); pp=op("pw_aff_copy"); mc=op("map_copy")
emp=op("set_is_empty",R=C.c_int); minus=op("set_subtract",2); union=op("set_union",2)
sc=op("set_coalesce"); sf=op("set_free"); pf=op("pw_aff_free")
apply=op("set_apply",2); ir=op("map_intersect_range",2)
move=fn("set_move_dims",p,p,C.c_int,C.c_uint,C.c_int,C.c_uint,C.c_uint)
def e(X):
    assert X
    v=emp(X); assert v>=0
    return bool(v)
def lin(*it,c=0): return str(c)+''.join(('%+d'%v)+name for v,name in it if v)
def matrixmap(M,b):
    a,z,c,d=M
    return mp(f"[n,m]->{{[p,q]->[x,y]:x={a}p+{z}q+{b[0]} and y={c}p+{d}q+{b[1]}}}")
arrows={}
for h in range(12):
    X,Y=mv(F[h],(1,1))
    for u,v,cx,cy,r in refs:
        a,b,c,d=r; k=F.index(mm(r,F[h]))
        side=lin((7*u,"p"),(7*v,"q"),(-7,"k"),c=u*X+v*Y)
        arrows[h,k]=mp(f"[n,m]->{{[p,q]->[x,y]:exists k:x={a}p+{b}q+{cx}k and y={c}p+{d}q+{cy}k and ((k<=0 and {side}<0) or (k>=1 and {side}>0))}}")
def orbit(w,deltas):
    p=w[:2]; f=w[2]; left=[]; right=[]
    for M,vi,desc in ((Id,F[f],left),(neg(inv[f]),inv[f],right)):
        x,y=mv(M,p); X,Y=mv(vi,(1,1))
        for i,(u,v,cut,sgn) in enumerate(((3,2,7,1),(1,0,0,-1),(0,1,0,-1))):
            if sgn*(u*(7*x+X)+v*(7*y+Y)-cut)>0 and all(sgn*(u*a+v*b)>=0 for a,b in (mv(M,z) for z in deltas)):
                desc.append(i)
    orb={}
    for h in range(12):
        if h in orb: continue
        orb[h]=(h,Id,(0,0)); queue=[h]
        for k in queue:
            _,M,b=orb[k]
            ops=[(ml[i][k],mm(S[i],M),plus(mv(S[i],b),T[i])) for i in left]
            ops += [(mr[i][k],M,plus(b,mv(F[k],T[i]))) for i in right]
            for t,R,d in ops:
                if t not in orb: orb[t]=(h,R,d); queue.append(t)
    return orb
def solve(gi,f,n0,m0,an,am):
    g=F[gi]; w=(*mv(g,(n0,m0)),f); P=supp(w)
    orb=orbit(w,[mv(g,t) for a,t in ((an,(1,0)),(am,(0,1))) if a])
    reps=[h for h in range(12) if orb[h][0]==h]
    common=["n>=0" if an else "n=0","m>=0" if am else "m=0"]
    head="[n,m,p,q]->"
    def cond(R,cx=0,cy=0):
        if R is None: return ["0=1"]
        return [lin((i,"p"),(j,"q"),(i*cx+j*cy,"k"),(-an*u,"n"),(-am*v,"m"),c=-z)+"<=0" for (i,j),u,v,z in zip(H,A,B,R)]
    def as_set(z):
        assert z
        return move(z,3,0,1,2,2)
    def spread(vals):
        L=[]
        for h in range(12):
            r,M,b=orb[h]; t=vals[r]
            L.append(t if r==h else apply(cp(t),matrixmap(M,b)))
        return L
    Z={}; Pos={}
    for h in reps:
        commonI=common+cond(P[h])
        IW=as_set(ss(head+"{ : "+" and ".join(commonI)+" }"))
        zeros=ss("[n,m]->{[p,q]:false}")
        lines=[" and ".join(cond(P[F.index(mm(r,F[h]))],cx,cy)) for u,v,cx,cy,r in refs]
        for a,b,c,d in inv:
            dom=" and ".join(commonI+[f"{a}p+{b}q>=0",f"{c}p+{d}q>=0"])
            def aff(v): return pa(head+"{ [("+v+")] : "+dom+" }")
            deg=aff("0"); one=aff("1")
            for linecond in lines:
                line=ss(head+"{ [k] : "+dom+" and "+linecond+" }")
                cnt=add(sub(hi(cp(line),0),lo(line,0)),pp(one))
                deg=pc(ua(deg,cnt)); assert deg
            top=aff(lin((10*an,"n"),(6*am,"m"),c=length(w)))
            zeros=union(zeros,as_set(sc(eq(deg,top)))); pf(one)
        Z[h]=sc(zeros); Pos[h]=sc(minus(IW,cp(Z[h])))
    Pos=spread(Pos); U={}; V={}
    for k in reps:
        u=cp(Z[k])
        for h in range(12):
            if (h,k) not in arrows or e(u) or e(Pos[h]): continue
            hit=apply(cp(Pos[h]),ir(mc(arrows[h,k]),cp(u)))
            u=sc(minus(u,sc(hit))); assert u
        U[k]=u; V[k]=sc(minus(cp(Z[k]),cp(u)))
    V=spread(V); hits=0
    for k in reps:
        for h in range(12):
            if (h,k) not in arrows or e(U[k]) or e(V[h]): continue
            hit=apply(cp(V[h]),ir(mc(arrows[h,k]),cp(U[k])))
            if not e(hit):
                print("CANDIDATE family, upper/lower finite parts, exact sources:",gi,f,n0,m0,an,am,h,k,fn("set_to_str",C.c_char_p,p)(hit)[:3000],flush=True)
                hits+=1
            sf(hit)
    active=any(not e(v) for v in V)
    for t in Pos+list(Z.values())+list(U.values())+V: sf(t)
    return int(active),hits

def inverse_pair(g,f): return F.index(mm(neg(inv[f]),F[g])),F.index(inv[f])
pairs=[(g,f) for g in range(12) for f in range(12) if (g,f)<=inverse_pair(g,f)]
def raypairs(n,m,an,am):
    def key(g,f): return mv(F[g],(n,m)),mv(F[g],(an,am)),f
    seen=set(); result=[]
    for g,f in pairs:
        k1=key(g,f); k2=key(*inverse_pair(g,f))
        if k1 not in seen and k2 not in seen: result.append((g,f))
        seen.update((k1,k2))
    assert seen=={key(g,f) for g in range(12) for f in range(12)}
    return result
start=time.monotonic()
print("last regular family 77:",pairs[77],solve(*pairs[77],3,3,1,1),flush=True)
classes=((0,3,0,1),(3,0,1,0),(1,3,0,1),(2,3,0,1),(3,1,1,0),(3,2,1,0))
jobs=[(cls,j,g,f) for cls in classes for j,(g,f) in enumerate(raypairs(*cls))]
assert len(jobs)==396
stats=Counter()
for i,(cls,j,g,f) in enumerate(jobs):
    result=solve(g,f,*cls); stats[cls,result]+=1
    if i%10==0 or result!=(0,0) or j==0:
        print("ray",i,"class",cls,"index",j,(g,f),"active,failures",result,"elapsed",round(time.monotonic()-start,1),flush=True)
    if result[1] or time.monotonic()-start>253: break
print("completed ray indices 0 through",i,"class totals",sorted(stats.items()),flush=True)
```
