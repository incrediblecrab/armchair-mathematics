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
refs={}
for v,vi in zip(F,inv):
    for s,c in ((s1,(2,-3)),(s2,(-1,2))):
        r=mm(mm(v,s),vi); a,b=mv(v,c)
        if (a,b)<(0,0): a,b=-a,-b
        refs[r]=a,b
assert len(refs)==6

# Check whether testing covers alone is plausible before using a two-cover
# local induction in place of arbitrary comparable pairs.
def coveraudit(N):
    G=[(0,0,0)]; ids={G[0]:0}; word=[""]; levels=[0]; nxt=[]
    for j,w in enumerate(G):
        if levels[j]==N: break
        for i in range(3):
            y=step(w,i)
            if y in ids: continue
            ids[y]=len(G); G.append(y); word.append(word[j]+str(i)); levels.append(levels[j]+1)
    up=[0]*len(G); covers=[0]*len(G); ideals=[]
    for j,W in enumerate(word):
        mask=1<<j
        if W:
            par=ids[G[j]]
            for k in range(len(W)):
                v=(0,0,0)
                for c in W[:k]+W[k+1:]: v=step(v,int(c))
                i=ids[v]; up[i]|=1<<j
                if levels[i]+1==levels[j]:
                    covers[i]|=1<<j; mask|=ideals[i]
        ideals.append(mask)
    def bits(m):
        while m:
            b=m&-m; yield b.bit_length()-1; m-=b
    hist=Counter(); ex=None
    for j,I in enumerate(ideals):
        P=Q=0
        for i in bits(I):
            if levels[i]+(up[i]&I).bit_count()>levels[j]:
                P|=1<<i; Q|=ideals[i]
        for i in bits(Q&~P):
            k=(P&covers[i]).bit_count(); hist[k]+=1
            if k==0 and ex is None: ex=word[j],word[i]
    print("cover-detector multiplicities through",N,sorted(hist.items()),"first cover-only failure",ex,flush=True)
coveraudit(42)

lib=C.CDLL(ctypes.util.find_library("isl")); ptr=C.c_void_p
def bind(name,R,*args):
    f=getattr(lib,"isl_"+name); f.restype=R; f.argtypes=list(args); return f
ctx=bind("ctx_alloc",ptr)()
def op(name,n=1,R=ptr): return bind(name,R,*([ptr]*n))
read=bind("set_read_from_str",ptr,ptr,C.c_char_p)
readpa=bind("pw_aff_read_from_str",ptr,ptr,C.c_char_p)
dimmin=bind("set_dim_min",ptr,ptr,C.c_int)
dimmax=bind("set_dim_max",ptr,ptr,C.c_int)
cp=op("set_copy"); pcp=op("pw_aff_copy")
padd=op("pw_aff_add",2); puadd=op("pw_aff_union_add",2); psub=op("pw_aff_sub",2)
pc=op("pw_aff_coalesce"); sc=op("set_coalesce"); eq=op("pw_aff_eq_set",2)
pieces=op("pw_aff_n_piece",R=C.c_int); basics=op("set_n_basic_set",R=C.c_int)
inter=op("pw_aff_intersect_domain",2); sf=op("set_free"); pf=op("pw_aff_free")
def lin(items,c=0):
    return str(c)+''.join(('%+d'%v)+name for v,name in items if v)
def experiment(g,f,h,j,n0,m0,an,am):
    start=time.monotonic()
    p=mv(F[g],(n0,m0)); w=(*p,f); P=support(w)
    header="[n,m,p,q] -> "
    common=["n>=0" if an else "n=0","m>=0" if am else "m=0"]
    a,b,c,d=inv[j]
    common += [lin([(a,"p"),(b,"q")])+">=0",lin([(c,"p"),(d,"q")])+">=0"]
    def cond(R,dr):
        if R is None: return ["0=1"]
        x,y=dr
        return [lin([(a,"p"),(b,"q"),(a*x+b*y,"k"),(-u*an,"n"),(-v*am,"m")],-z)+"<=0"
                for (a,b),z,u,v in zip(H,R,A,B)]
    common+=cond(P[h],(0,0))
    def pwa(val):
        return readpa(ctx,(header+"{ [] -> [("+val+")] : "+" and ".join(common)+" }").encode())
    # dim_min/max over a one-dimensional set return *parameter-domain*
    # functions, i.e. functions on a parameter space, not on tuple [].
    def param_aff(val):
        return readpa(ctx,(header+"{ [("+val+")] : "+" and ".join(common)+" }").encode())
    deg=param_aff("0"); one=param_aff("1")
    assert deg and one
    for r,dr in refs.items():
        R=P[F.index(mm(r,F[h]))]
        line=read(ctx,(header+"{ [k] : "+" and ".join(common+cond(R,dr))+" }").encode())
        assert line
        lo=dimmin(cp(line),0); hi=dimmax(line,0)
        cnt=pc(padd(psub(hi,lo),pcp(one)))
        deg=pc(puadd(deg,cnt))
        assert deg
        print("  degree pieces",pieces(deg),"seconds",round(time.monotonic()-start,2),flush=True)
    top=param_aff(lin([(10*an,"n"),(6*am,"m")],length(w)))
    zeros=sc(eq(deg,top)); assert zeros
    print("stratum",g,f,h,j,n0,m0,an,am,"zero polyhedra",basics(zeros),"seconds",round(time.monotonic()-start,2),flush=True)
    sf(zeros); pf(one)
for args in ((0,0,0,0,3,3,1,1),(8,9,5,4,3,3,1,1),(8,9,5,4,3,1,1,0)):
    experiment(*args)
```
