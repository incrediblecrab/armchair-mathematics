```python
import ctypes as C
from ctypes.util import find_library
from itertools import product
from time import monotonic

lib = C.CDLL(find_library("isl"))
P, S, N = C.c_void_p, C.c_char_p, C.c_int
def bind(name, args, result=P):
    f = getattr(lib, "isl_" + name)
    f.argtypes, f.restype = args, result
    return f

ctx = bind("ctx_alloc", [])()
def reader(kind):
    f = bind(kind+"_read_from_str", [P,S])
    def read(text):
        obj = f(ctx,text.encode())
        if not obj:
            raise ValueError(text)
        return obj
    return read

st, mp, pw = map(reader, ("set","map","pw_aff"))
sc = bind("set_copy",[P])
mc = bind("map_copy",[P])
coal = bind("set_coalesce",[P])
union = bind("set_union",[P,P])
minus = bind("set_subtract",[P,P])
apply = bind("set_apply",[P,P])
equal = bind("set_is_equal",[P,P],N)
empty = bind("set_is_empty",[P],N)
pieces = bind("set_n_basic_set",[P],N)
dom = bind("map_intersect_domain",[P,P])
rng = bind("map_intersect_range",[P,P])
lo = bind("map_dim_min",[P,N])
hi = bind("map_dim_max",[P,N])
pc = bind("pw_aff_coalesce",[P])
psub = bind("pw_aff_sub",[P,P])
padd = bind("pw_aff_union_add",[P,P])
plusval = bind("pw_aff_add_constant_val",[P,P])
one = bind("val_one",[P])
pdom = bind("pw_aff_intersect_domain",[P,P])
zeros = bind("pw_aff_zero_set",[P])
mapempty = bind("map_is_empty",[P],N)

D = (1,2,1,0,2,1,0,2,1,0)
E = (2,1)
def s(i,v):
    x,y = v
    return ((8-x,y),(y,x),(x,-y))[i]
def wordimage(word,v=E):
    for i in reversed(word):
        v=s(i,v)
    return v
def length(v):
    x,y=v
    return abs(x//4)+abs(y//4)+abs((x-y)//8)+abs((x+y)//8)
def subwords(word):
    A={E}
    for i in reversed(word):
        A |= {s(i,v) for v in A}
    return A
assert wordimage(D)==(-14,-7)
R=sorted({(h*a,k*b) for a,b in ((1,2),(2,1)) for h,k in product((-1,1),repeat=2)})
def F(x,y):
    return (x,y,x+y,x-y)
def octagon(word):
    A=subwords(word)
    assert length(wordimage(word))==len(word)
    out={}
    for a,b in R:
        V={((x-a)//8,(y-b)//8) for x,y in A if (x-a)%8==(y-b)%8==0}
        fs=list(zip(*(F(x,y) for x,y in V)))
        bounds=tuple((min(c),max(c)) for c in fs)
        (l,h),(m,k)=bounds[:2]
        assert V=={(i,j) for i in range(l,h+1) for j in range(m,k+1)
                   if all(L<=t<=H for (L,H),t in zip(bounds,F(i,j)))}
        out[a,b]=bounds
    return out

rates=(2,2,3,3)
def constraints(B,i="i",j="j",shift=0):
    fs=(i,j,f"({i})+({j})",f"({i})-({j})")
    return " and ".join(f"{a}-({r}*(n-1+{shift})) <= ({f}) <= {b}+({r}*(n-1+{shift}))"
                        for (a,b),r,f in zip(B,rates,fs))
def model(B,shift=0):
    return {r:st("{ [n,i,j] : n>=1 and "+constraints(B[r],shift=shift)+" }") for r in R}
def trans(r,i):
    a,b=r
    return (((-a,b),"1-i","j"), ((b,a),"j","i"), ((a,-b),"i","-j"))[i]
def induction(tail):
    B=octagon(D+tail)
    I=model(B)
    A={r:sc(z) for r,z in I.items()}
    for i in reversed(D):
        old=A
        A={}
        for r in R:
            t,x,y=trans(r,i)
            op=mp("{ [n,i,j] -> [m,u,v] : m=n and u="+x+" and v="+y+" }")
            A[t]=coal(union(sc(old[t]),apply(sc(old[r]),op)))
    nxt=model(B,1)
    assert all(equal(A[r],nxt[r])==1 for r in R)
    print("Induction certified for tail",tail,"; bounds at n=1:",[B[r] for r in R],flush=True)
    return B,I

start=monotonic()
BU,U=induction((2,1,2,1))
BW,I=induction((2,1))
print("Residue order:",R,flush=True)

# Every integer k gives one left reflection in the chosen direction.
def line(r,d):
    a,b=r
    return (((-a,b),"k-i","j"), ((a,-b),"i","k-j"),
            ((b,a),"j+k","i-k"), ((-b,-a),"k-j","k-i"))[d]
def fiber(B,I,r,d):
    t,x,y=line(r,d)
    return dom(mp("{ [n,i,j] -> [k] : "+constraints(B[t],x,y)+" }"),sc(I[r]))
def chord(f):
    return plusval(psub(hi(mc(f),0),lo(f,0)),one(ctx))

Z={}
for r in R:
    q=pdom(pw("{ [n,i,j] -> [(-10*n-2)] }"),sc(I[r]))
    for d in range(4):
        # The fiber is an integer interval since all eight facet bounds are linear in k.
        # union_add treats a missing fiber as contributing zero.
        q=pc(padd(q,chord(fiber(BW,I,r,d))))
    Z[r]=coal(zeros(q))
    assert Z[r] and empty(Z[r])==0
    print("Computed zero locus",r,"basic sets",pieces(Z[r]),"elapsed",round(monotonic()-start,1),flush=True)

Pos={r:coal(minus(sc(I[r]),sc(Z[r]))) for r in R}
def normal(d,i,j,a,b):
    X,Y=f"(8*{i}+{a})",f"(8*{j}+{b})"
    return (X,Y,f"({X}-{Y})",f"({X}+{Y})")[d]
violations=[]
for r in R:
    for d in range(4):
        t,_,_=line(r,d)
        invariant=("v=j","u=i","u+v=i+j","u-v=i-j")[d]
        h=normal(d,"i","j",*r)
        k=normal(d,"u","v",*t)
        e=(2,1,1,3)[d]
        # Up iff x and the fundamental alcove are on the same side of the mirror.
        up=f"(({k}>{h} and {k}+{h}>{2*e}) or ({k}<{h} and {k}+{h}<{2*e}))"
        op=mp("{ [n,i,j] -> [m,u,v] : m=n and "+invariant+" and "+up+" }")
        bad=rng(dom(op,sc(Z[r])),sc(Pos[t]))
        status=mapempty(bad)
        assert status in (0,1)
        if not status:
            violations.append((r,d))
print("All n>=1: nonempty zero-to-positive upward edge relations:",violations,flush=True)
A0=subwords((2,1))
print("n=0 interval:",sorted(A0),"; degrees:",
      [sum((a==x and (b+y)%8==0) or (b==y and (a+x)%8==0)
           or (a+b==x+y and (a-y)%8==0) or (a-b==x-y and (a+y)%8==0)
           for a,b in A0) for x,y in sorted(A0)])
```
