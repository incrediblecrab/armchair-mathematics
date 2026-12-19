```python
# Complete the three unrestricted top strata not reached before timeout.
# This run is self-contained; U,V,X,Y and the reflection parameter K are unbounded.
import ctypes as C
from ctypes.util import find_library
from functools import lru_cache as memo
from itertools import product, combinations
from collections import deque
from hashlib import sha256
from time import monotonic

start = monotonic()
lib = C.CDLL(find_library("isl"))
P, I = C.c_void_p, C.c_int
@memo(None)
def fn(name, ret, *args):
    f = getattr(lib, "isl_"+name)
    f.restype, f.argtypes = ret, args
    return f
ctx = fn("ctx_alloc", P)()
fn("options_set_on_error", I, P, I)(ctx, 1)
free = C.CDLL(None).free
free.argtypes, free.restype = [P], None
def check(p):
    if not p:
        raise RuntimeError(fn("ctx_last_error_msg", C.c_char_p, P)(ctx))
    return p
class O:
    def __init__(self, t, p):
        self.t, self.p = t, check(p)
    def __del__(self):
        if getattr(self,"p",None):
            fn(self.t+"_free",P,P)(self.p)
    def cp(self):
        return fn(self.t+"_copy",P,P)(self.p)
    def text(self):
        p = check(fn(self.t+"_to_str",P,P)(self.p))
        try:
            return C.string_at(p)
        finally:
            free(p)
    def empty(self):
        b = fn(self.t+"_is_empty",I,P)(self.p)
        assert b >= 0
        return bool(b)
def read(t,s):
    return O(t,fn(t+"_read_from_str",P,P,C.c_char_p)(ctx,s.encode()))
def op(name,t,*args,ints=()):
    f=fn(name,P,*([P]*len(args)),*([I]*len(ints)))
    return O(t,f(*(a.cp() for a in args),*ints))
def co(a): return op(a.t+"_coalesce",a.t,a)
def union(a,b): return b if a is None else op(a.t+"_union",a.t,a,b)
def meet(a,b): return op(a.t+"_intersect",a.t,a,b)
def minus(a,b): return op(a.t+"_subtract",a.t,a,b)
def compose(a,b): return op("map_apply_range","map",a,b)
def asmap(s): return op("map_move_dims","map",op("map_from_domain","map",s),ints=(3,0,2,2,2))
def sample(m,n):
    s=op("set_flatten","set",op("map_wrap","set",m))
    pt=op("set_sample_point","point",s)
    f=fn("point_get_coordinate_val",P,P,I,I)
    return tuple(int(O("val",f(pt.p,3,i)).text()) for i in range(n))

F=[(a,b) for a,b in product(range(1,5),repeat=2) if b not in (a,5-a)]
D=((0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1))
wt=((1,0),(0,1),(0,-1),(-1,0))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def mul(s,x): return tuple(s*a for a in x)
def lin(t,names):
    s=str(t[0]) if t[0] else ""
    for c,v in zip(t[1:],names):
        if c:
            s+=("+" if c>0 else "-")+("" if abs(c)==1 else str(abs(c))+"*")+v
    return s.lstrip("+") or "0"
@memo(None)
def h(c,i,s):
    p,q=c
    return tuple((i-r)//4+(v-s)//4+1 for r,v in enumerate((p,q,5-q,5-p),1))
@memo(None)
def templates(c):
    A=[{} for g in D]
    for i,s,m in product(range(1,5),repeat=3):
        ix=((i-1)*4+s-1)*4+m-1
        for S in combinations(range(4),m):
            g=tuple(sum(wt[r][j] for r in S) for j in (0,1))
            v=sum(h(c,i,s)[r] for r in S)
            d=A[D.index(g)]
            d[ix]=max(v,d.get(ix,v))
    return tuple(tuple(d.items()) for d in A)

@memo(None)
def charts(c):
    out=[]
    for sx,sy in product((-1,1),repeat=2):
        for rev in (0,1):
            M=(0,sx,-sy) if not rev else (0,-sx,sy)
            N=(0,0,sy) if not rev else (0,sx,0)
            uv=((sx,sx),(0,sy)) if not rev else ((0,sx),(sy,sy))
            def visit(m,n,fm,fr):
                H=[]
                slopes=[]
                for i,j in wt:
                    a=i*uv[0][0]+j*uv[1][0]
                    b=i*uv[0][1]+j*uv[1][1]
                    slopes.append((a*m+b*n,a*fm,b*fr))
                for i,s in product(range(1,5),repeat=2):
                    v=sorted((add(t,(a,0,0)) for t,a in zip(slopes,h(c,i,s))),reverse=True)
                    for a,b in zip(v,v[1:]):
                        if a[1]<b[1]:
                            assert fm
                            visit(m,n,False,fr)
                            visit(m+1,n,True,fr)
                            return
                        if a[2]<b[2]:
                            assert fr
                            visit(m,n,fm,False)
                            visit(m,n+1,fm,True)
                            return
                    acc=(0,0,0)
                    for row in v:
                        acc=add(acc,row)
                        H.append(acc)
                guard=(lin(M,"UV")+(" >= " if fm else " = ")+str(m),
                       lin(N,"UV")+(" >= " if fr else " = ")+str(n))
                out.append((guard,tuple(H),m,n,M,N))
            visit(0,0,True,True)
    return tuple(out)
@memo(None)
def bounds(ch,c):
    _,H,m,n,M,N=ch
    out=[]
    for g,items in zip(D,templates(c)):
        B={add(H[ix],(-v,0,0)) for ix,v in items}
        for e in sorted(B):
            if any(d!=e and all(a<=b for a,b in zip(d,e)) for d in B):
                continue
            v,a,b=e
            rhs=add((v-a*m-b*n,0,0),add(mul(a,M),mul(b,N)))
            if g==(0,0) and rhs[1:]==(0,0) and rhs[0]>=0: continue
            out.append((g,rhs))
    return tuple(out)
X,Y,K=(0,1,0,0),(0,0,1,0),(0,0,0,1)
def rays(c):
    a,b=c
    return (((5-a,b),add(mul(-1,X),K),Y),
            ((a,5-b),X,add(mul(-1,Y),K)),
            ((b,a),add(Y,K),add(X,mul(-1,K))),
            ((5-b,5-a),add(mul(-1,Y),K),add(mul(-1,X),K)))
@memo(None)
def ineq(ch,c,r=X,s=Y):
    return tuple(lin(add(mul(i,r),mul(j,s)),"XYK")+" <= "+lin(rhs,"UV")
                 for (i,j),rhs in bounds(ch,c))
@memo(None)
def order(w,x):
    bits=["[U,V] -> [X,Y] : "+" and ".join(ch[0]+ineq(ch,x)) for ch in charts(w)]
    return co(read("map","{ "+"; ".join(bits)+" }"))
def aff(s): return read("pw_aff","{ [U,V,X,Y] -> [("+s+")] }")
def pa(n,*args): return op("pw_aff_"+n,"pw_aff",*args)
@memo(None)
def length(w):
    a,b=w
    ts=[((2*a-1)//4,2,0),((2*b-1)//4,0,2),((a-b)//4+1,1,-1),((a+b-1)//4,1,1)]
    fs=[pa("max",aff(lin(t,"UV")),aff(lin(mul(-1,t),"UV"))) for t in ts]
    return pa("add",pa("add",fs[0],fs[1]),pa("add",fs[2],fs[3]))
@memo(None)
def regions(w,x):
    Z=Pos=None
    for ch in charts(w):
        gs=ch[0]+ineq(ch,x)
        dom=read("set","{ [U,V,X,Y] : "+" and ".join(gs)+" }")
        if dom.empty(): continue
        defect=pa("neg",pa("intersect_domain",length(w),dom))
        for rc,r,s in rays(x):
            line=read("map","{ [U,V,X,Y] -> [K] : "+" and ".join(gs+ineq(ch,rc,r,s))+" }")
            if line.empty(): continue
            lo=op("map_dim_min","pw_aff",line,ints=(0,))
            hi=op("map_dim_max","pw_aff",line,ints=(0,))
            defect=co(pa("union_add",defect,pa("add",pa("sub",hi,lo),aff("1"))))
        z=op("pw_aff_zero_set","set",defect)
        p=op("pw_aff_pos_set","set",defect)
        assert minus(dom,union(z,p)).empty()
        Z,Pos=union(Z,asmap(z)),union(Pos,asmap(p))
    Z,Pos=co(Z),co(Pos)
    assert minus(order(w,x),union(Z,Pos)).empty() and meet(Z,Pos).empty()
    if w==x:
        assert minus(read("map","{ [u,v] -> [u,v] }"),Z).empty()
    return Z,Pos
@memo(None)
def up(z,x):
    eq=("V=Y","U=X","U+V=X+Y","U-V=X-Y")
    gs=["[U,V] -> [X,Y] : "+s for (rc,_,_),s in zip(rays(x),eq) if rc==z]
    if not gs: return None
    assert x!=z
    return co(meet(order(z,x),read("map","{ "+"; ".join(gs)+" }")))

# Independent positive control: choose the first zero below a positive
# in breadth-first order, before computing the Presburger relations.
E=(1,2)
def step(y,j):
    p,q=y
    return ((1-p,q),(q,p),(p,5-q))[j]
def run(word):
    y=E
    for j in word: y=step(y,j)
    return y
def fmt(word): return "".join("abc"[j] for j in word) or "e"
words={E:()}
queue=deque([E])
while queue:
    y=queue.popleft()
    if len(words[y])==12: continue
    for j in range(3):
        v=step(y,j)
        if v not in words:
            words[v]=words[y]+(j,)
            queue.append(v)
ideals,down={E:{E}},{}
found=False
for w,word in words.items():
    if word:
        j=word[-1]
        A=ideals[step(w,j)]
        ideals[w]=A|{step(y,j) for y in A}
    down[w]={run(word[:i]+word[i+1:]) for i in range(len(word))}
    assert len(down[w])==len(word)
    if found: continue
    adj={y:set() for y in ideals[w]}
    for y in adj:
        for x in down[y]:
            adj[x].add(y)
            adj[y].add(x)
    positives={y for y in adj if len(adj[y])>len(word)}
    below=set().union(*(ideals[y] for y in positives))
    for x in sorted(below-positives,key=lambda y:(len(words[y]),words[y])):
        upx=sorted(adj[x]-down[x],key=lambda y:(len(words[y]),words[y]))
        z=min((z for z in positives if x in ideals[z]),key=lambda y:(len(words[y]),words[y]))
        print("Independent positive control: w,x,z =",fmt(word),fmt(words[x]),fmt(words[z]),
              "interval size",len(adj),"degrees w,x,z",len(adj[w]),len(adj[x]),len(adj[z]),
              "all upward images (word,degree)",[(fmt(words[y]),len(adj[y])) for y in upx],flush=True)
        assert set(upx)&positives
        found=True
        break

def search(w):
    R={x:regions(w,x) for x in F}
    mask=0
    digest=sha256()
    for i,x in enumerate(F):
        Z=R[x][0]
        H=Z
        for y in F:
            edge=up(y,x)
            if edge is not None:
                H=co(minus(H,compose(R[y][1],edge)))
        if not minus(Z,H).empty(): mask|=1<<i
        for o in (Z,R[x][1],H):
            digest.update(o.text()+b"\0")
        for z in F:
            product_map=op("map_range_product","map",R[z][1],H)
            T=op("map_intersect_range","map",product_map,op("map_wrap","set",order(z,x)))
            if not T.empty():
                print("SURVIVOR: w,z,x finite parts",w,z,x,
                      "translation pairs in the same order",sample(T,6),flush=True)
                return False
    print("Unrestricted top",w,"all 64 unbounded triple relations EMPTY;",
          "source finite parts admitting a positive detecting edge",
          [x for i,x in enumerate(F) if mask>>i&1],
          "relation SHA256",digest.hexdigest(),"seconds",round(monotonic()-start,1),flush=True)
    return True

for w in [(3,4),(4,2),(4,3)]:
    if not search(w): break
```
