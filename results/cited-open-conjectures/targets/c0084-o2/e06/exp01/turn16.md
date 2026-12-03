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
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def corner():
    tops={(*mv(g,(n,m)),f) for n in range(3) for m in range(3) for g in F for f in range(12)}
    bound=max(map(length,tops)); E=(0,0,0)
    G=[E]; ids={E:0}; W=[""]; L=[0]; parents=[(0,0)]
    for j,w in enumerate(G):
        if L[j]==bound: break
        for i in range(3):
            y=step(w,i)
            if y not in ids:
                ids[y]=len(G); G.append(y); W.append(W[j]+str(i)); L.append(L[j]+1); parents.append((j,i))
    mult=[[ids.get(step(w,i),-1) for w in G] for i in range(3)]
    ideal=[1]; down=[[]]; up=[0]*len(G)
    for j in range(1,len(G)):
        h,i=parents[j]; dn=[h]+[mult[i][k] for k in down[h]]
        assert len(set(dn))==L[j] and min(dn)>=0
        down.append(dn); u=1<<j; J=u
        for k in dn:
            up[k]|=u
            if L[k]+1==L[j]: J|=ideal[k]
        ideal.append(J)
    def degree(i,j): return L[i]+(up[i]&ideal[j]).bit_count()
    pairs=zeros=below=bad=0; active=0; hist=Counter()
    for w in tops:
        j=ids[w]; J=ideal[j]; P=D=0; pairs+=J.bit_count()
        for i in bits(J):
            v=degree(i,j)-L[j]; assert v>=0
            if v: P|=1<<i; D|=ideal[i]
        zeros+=J.bit_count()-P.bit_count()
        Q=D&~P; below+=Q.bit_count(); active+=bool(Q)
        for i in bits(Q):
            k=(P&up[i]).bit_count(); hist[k]+=1; bad+=not k
    print("finite corner: tops, max length, interval pairs, zeros, zeros below positives, active tops, failures:",
          len(tops),bound,pairs,zeros,below,active,bad,"detector histogram",sorted(hist.items()),flush=True)
    assert bad==0
    j=W.index("21201201201212"); i=W.index("01201")
    print("non-cover control: top, source, interval size, source degree, complete upward neighbor (word,length,degree) list:",
          W[j],W[i],ideal[j].bit_count(),degree(i,j),[(W[y],L[y],degree(y,j)) for y in bits(up[i]&ideal[j])],flush=True)
corner()

refs=[]
for u,v in H[:6]:
    for x,y in {mv(M,c) for M in F for c in ((2,-3),(-1,2))}:
        r=(1-x*u,-x*v,-y*u,1-y*v)
        if r in F and x*u+y*v==2:
            refs.append((u,v,x,y,r)); break
assert len(refs)==6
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
def solve(gi,f):
    g=F[gi]; w=(*mv(g,(3,2)),f); P=supp(w)
    orb=orbit(w,[mv(g,(1,0))])
    reps=[h for h in range(12) if orb[h][0]==h]
    head="[n,m,p,q]->"
    def cond(R,cx=0,cy=0):
        if R is None: return ["0=1"]
        return [lin((i,"p"),(j,"q"),(i*cx+j*cy,"k"),(-u,"n"),c=-z)+"<=0" for (i,j),u,z in zip(H,A,R)]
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
        commonI=["n>=0","m=0"]+cond(P[h])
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
            zeros=union(zeros,as_set(sc(eq(deg,aff(f"10n+{length(w)}"))))); pf(one)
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
                print("CANDIDATE family, upper/lower finite parts, exact sources:",gi,f,h,k,fn("set_to_str",C.c_char_p,p)(hit)[:3000],flush=True)
                hits+=1
            sf(hit)
    active=any(not e(v) for v in V)
    for t in Pos+list(Z.values())+list(U.values())+V: sf(t)
    return int(active),hits

def inverse_pair(g,f): return F.index(mm(neg(inv[f]),F[g])),F.index(inv[f])
pairs=[(g,f) for g in range(12) for f in range(12) if (g,f)<=inverse_pair(g,f)]
assert len(pairs)==78 and pairs[42]==(4,0)
start=time.monotonic(); stats=Counter()
for j in range(45,78):
    g,f=pairs[j]; result=solve(g,f); stats[result]+=1
    if j%5==0 or result!=(0,0):
        print("ray",318+j,"class (n>=3,m=2) index",j,(g,f),"active,failures",result,"elapsed",round(time.monotonic()-start,1),flush=True)
    if result[1]: break
print("completed ray indices 363 through",318+j,"totals",sorted(stats.items()),flush=True)
```
