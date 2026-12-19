```python
# Self-contained: no files or Python state from a previous run are needed.
import ctypes as C
from ctypes.util import find_library
from functools import lru_cache as cache
from itertools import product, combinations
from hashlib import sha256
from time import monotonic

t0 = monotonic()
lib = C.CDLL(find_library("isl"))
P, I = C.c_void_p, C.c_int
@cache(None)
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
class Obj:
    def __init__(self, kind, ptr):
        self.kind, self.p = kind, check(ptr)
    def __del__(self):
        if getattr(self,"p",None):
            fn(self.kind+"_free",P,P)(self.p)
    def cp(self):
        return fn(self.kind+"_copy",P,P)(self.p)
    def text(self):
        p = check(fn(self.kind+"_to_str",P,P)(self.p))
        try:
            return C.string_at(p).decode()
        finally:
            free(p)
    def empty(self):
        a = fn(self.kind+"_is_empty",I,P)(self.p)
        assert a>=0
        return bool(a)
def read(kind,s):
    return Obj(kind,fn(kind+"_read_from_str",P,P,C.c_char_p)(ctx,s.encode()))
def op(name,out,*objs,ints=()):
    f=fn(name,P,*([P]*len(objs)),*([I]*len(ints)))
    return Obj(out,f(*(o.cp() for o in objs),*ints))
def co(o):
    return op(o.kind+"_coalesce",o.kind,o)
def union(a,b):
    return b if a is None else op(a.kind+"_union",a.kind,a,b)
def meet(a,b):
    return op(a.kind+"_intersect",a.kind,a,b)
def minus(a,b):
    return op(a.kind+"_subtract",a.kind,a,b)
def compose(a,b):
    return op("map_apply_range","map",a,b)
def asmap(s):
    return op("map_move_dims","map",op("map_from_domain","map",s),ints=(3,0,2,2,2))
def sample(m,n):
    s=op("set_flatten","set",op("map_wrap","set",m))
    pt=op("set_sample_point","point",s)
    f=fn("point_get_coordinate_val",P,P,I,I)
    return tuple(int(Obj("val",f(pt.p,3,i)).text()) for i in range(n))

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
@cache(None)
def h(c,i,s):
    p,q=c
    return tuple((i-r)//4+(v-s)//4+1 for r,v in enumerate((p,q,5-q,5-p),1))
@cache(None)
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
def maximal(c,U,V): return [U+" <= -1",V+" >= "+str(int(c[1]<3))]
def cond(gs): return " and ".join(gs) or "1=1"

# The chamber variables are m=||U|-|V||, n=min(|U|,|V|).
# A split partitions a free nonnegative integer coordinate into its
# first layer and its entire remaining tail.
@cache(None)
def charts(c,par):
    out=[]
    for sx,sy in ([(-1,1)] if par else product((-1,1),repeat=2)):
        for rev in (0,1):
            M=(0,sx,-sy) if not rev else (0,-sx,sy)
            N=(0,0,sy) if not rev else (0,sx,0)
            uv=((sx,sx),(0,sy)) if not rev else ((0,sx),(sy,sy))
            def visit(m,n,fm,fn_):
                H=[]
                slopes=[]
                for i,j in wt:
                    a=i*uv[0][0]+j*uv[1][0]
                    b=i*uv[0][1]+j*uv[1][1]
                    slopes.append((a*m+b*n,a*fm,b*fn_))
                for i,s in product(range(1,5),repeat=2):
                    v=sorted((add(t,(a,0,0)) for t,a in zip(slopes,h(c,i,s))),reverse=True)
                    for a,b in zip(v,v[1:]):
                        if a[1]<b[1]:
                            assert fm
                            visit(m,n,False,fn_)
                            visit(m+1,n,True,fn_)
                            return
                        if a[2]<b[2]:
                            assert fn_
                            visit(m,n,fm,False)
                            visit(m,n+1,fm,True)
                            return
                    acc=(0,0,0)
                    for row in v:
                        acc=add(acc,row)
                        H.append(acc)
                guard=[lin(M,"UV")+(" >= " if fm else " = ")+str(m),
                       lin(N,"UV")+(" >= " if fn_ else " = ")+str(n)]
                if par: guard+=maximal(c,"U","V")
                out.append((tuple(guard),tuple(H),m,n,M,N))
            visit(0,0,True,True)
    return tuple(out)
@cache(None)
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
@cache(None)
def ineq(ch,c,r=X,s=Y):
    return tuple(lin(add(mul(i,r),mul(j,s)),"XYK")+" <= "+lin(rhs,"UV")
                 for (i,j),rhs in bounds(ch,c))
def guards(ch,x,par):
    return list(ch[0])+list(ineq(ch,x))+(maximal(x,"X","Y") if par else [])
@cache(None)
def order(w,x,par):
    parts=["[U,V] -> [X,Y] : "+cond(guards(ch,x,par)) for ch in charts(w,par)]
    return co(read("map","{ "+"; ".join(parts)+" }"))
def aff(s): return read("pw_aff","{ [U,V,X,Y] -> [("+s+")] }")
def pa(n,*args): return op("pw_aff_"+n,"pw_aff",*args)
@cache(None)
def length(w):
    a,b=w
    ts=[((2*a-1)//4,2,0),((2*b-1)//4,0,2),((a-b)//4+1,1,-1),((a+b-1)//4,1,1)]
    fs=[pa("max",aff(lin(t,"UV")),aff(lin(mul(-1,t),"UV"))) for t in ts]
    return pa("add",pa("add",fs[0],fs[1]),pa("add",fs[2],fs[3]))
@cache(None)
def regions(w,x,par):
    Z=Pp=None
    for ch in charts(w,par):
        gs=guards(ch,x,par)
        dom=read("set","{ [U,V,X,Y] : "+cond(gs)+" }")
        if dom.empty(): continue
        defect=pa("neg",pa("intersect_domain",length(w),dom))
        for rc,r,s in rays(x):
            line=read("map","{ [U,V,X,Y] -> [K] : "+cond(gs+list(ineq(ch,rc,r,s)))+" }")
            if line.empty(): continue
            lo=op("map_dim_min","pw_aff",line,ints=(0,))
            hi=op("map_dim_max","pw_aff",line,ints=(0,))
            defect=co(pa("union_add",defect,pa("add",pa("sub",hi,lo),aff("1"))))
        z=op("pw_aff_zero_set","set",defect)
        p=op("pw_aff_pos_set","set",defect)
        assert minus(dom,union(z,p)).empty()
        Z=union(Z,asmap(z))
        Pp=union(Pp,asmap(p))
    empty=lambda:read("map","{ [U,V] -> [X,Y] : 1=0 }")
    Z=co(Z) if Z else empty()
    Pp=co(Pp) if Pp else empty()
    assert minus(order(w,x,par),union(Z,Pp)).empty() and meet(Z,Pp).empty()
    if w==x:
        gs=["U=X","V=Y"]+(maximal(w,"U","V") if par else [])
        assert minus(read("map","{ [U,V] -> [X,Y] : "+cond(gs)+" }"),Z).empty()
    return Z,Pp

@cache(None)
def up(z,x):
    eq=("V=Y","U=X","U+V=X+Y","U-V=X-Y")
    gs=["[U,V] -> [X,Y] : "+s for (rc,_,_),s in zip(rays(x),eq) if rc==z]
    if not gs: return None
    assert x!=z
    return co(meet(order(z,x,False),read("map","{ "+"; ".join(gs)+" }")))

# Test the existential triple BEFORE projecting: integer emptiness of
# {(w,[z,x]): (w,z) in P, (w,x) in H, (z,x) in Bruhat order}.
def triples(Pz,H,z,x,par):
    joint=op("map_range_product","map",Pz,H)
    return op("map_intersect_range","map",joint,op("map_wrap","set",order(z,x,par)))

def safe(w,x,Z,par):
    H=Z
    for y in F:
        A=up(y,x)
        if A is not None:
            # Even in parabolic mode y is an arbitrary reflection IMAGE,
            # not required maximal. Lemma 6.1 supplies its coset's defect.
            Py=regions(w,y,False)[1]
            H=co(minus(H,compose(Py,A)))
    return H

def search(par):
    print("BEGIN", "J={a,c}" if par else "unrestricted",flush=True)
    total=checks=hits=0
    proof=sha256()
    for w in F:
        r={x:regions(w,x,par) for x in F}
        flags=[]
        rowhits=0
        for x in F:
            Z=r[x][0]
            H=Z if par else safe(w,x,Z,False)
            if not par: rowhits+=not minus(Z,H).empty()
            strong=[]
            for z in F:
                T=triples(r[z][1],H,z,x,par)
                checks+=1
                if T.empty(): continue
                if par: strong.append(z)
                else:
                    print("FULL SURVIVOR: w,z,x finite parts",w,z,x,
                          "translations (w,z,x)",sample(T,6),flush=True)
                    return False
            if strong:
                H=safe(w,x,Z,True)
                for z in strong:
                    T=triples(r[z][1],H,z,x,True)
                    if not T.empty():
                        print("PARABOLIC SURVIVOR: w,z,x finite parts",w,z,x,
                              "translations (w,z,x)",sample(T,6),flush=True)
                        return False
            flags.append(sum(1<<F.index(z) for z in strong))
            for o in (Z,r[x][1],H):
                proof.update(o.text().encode()+b"\0")
        total+=sum(i.bit_count() for i in flags)
        hits+=rowhits
        print("w",w,"positive-above-zero target masks" if par else "source strata with detecting edges",
              flags if par else rowhits,"candidate triples tested cumulatively",checks,
              "lookup misses 0; seconds",round(monotonic()-t0,1),flush=True)
    print("COMPLETE", "J={a,c}" if par else "unrestricted",
          "unbounded finite-part triples",checks,
          "positive-above-zero strata" if par else "source strata with detecting edges",
          total if par else hits,"misses 0; relation SHA256",proof.hexdigest(),flush=True)
    return True

if search(True):
    search(False)
```
