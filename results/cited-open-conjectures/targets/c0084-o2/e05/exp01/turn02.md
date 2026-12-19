```python
import os, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="lookup_c2_", dir=".")).resolve()
print("Exact-search workspace:", work, flush=True)
src = r'''
import ctypes as C
from ctypes.util import find_library
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

home = Path(__file__).resolve().parent
lib = C.CDLL(find_library("isl"))
P, I = C.c_void_p, C.c_int
def bind(name, result, *args):
    f = getattr(lib, "isl_"+name)
    f.restype, f.argtypes = result, args
    return f
ctx = bind("ctx_alloc", P)()
bind("options_set_on_error", I, P, I)(ctx, 1)
errmsg = bind("ctx_last_error_msg", C.c_char_p, P)
def check(p):
    if not p:
        raise RuntimeError(errmsg(ctx))
    return p

class Obj:
    def __init__(self, kind, ptr):
        self.kind, self.p = kind, check(ptr)
    def __del__(self):
        if getattr(self,"p",None):
            bind(self.kind+"_free",P,P)(self.p)
    def cp(self):
        return bind(self.kind+"_copy",P,P)(self.p)
    def text(self):
        p = check(bind(self.kind+"_to_str",P,P)(self.p))
        try:
            return C.string_at(p).decode()
        finally:
            free(p)
    def empty(self):
        n = bind(self.kind+"_is_empty",I,P)(self.p)
        if n < 0:
            raise RuntimeError(errmsg(ctx))
        return bool(n)
free = C.CDLL(None).free
free.argtypes, free.restype = [P], None
def read(kind, s):
    p = bind(kind+"_read_from_str",P,P,C.c_char_p)(ctx,s.encode())
    if not p:
        raise RuntimeError((errmsg(ctx),s[:1200]))
    return Obj(kind,p)
def op(name, out, *args, ints=()):
    f = bind(name,P,*([P]*len(args)),*([I]*len(ints)))
    return Obj(out, f(*(a.cp() for a in args),*ints))
def co(a):
    return op(a.kind+"_coalesce",a.kind,a)
def union(a,b):
    return b if a is None else op(a.kind+"_union",a.kind,a,b)
def asmap(s):
    m = op("map_from_domain","map",s)
    return op("map_move_dims","map",m,ints=(3,0,2,2,2))
def compose(a,b):
    return op("map_apply_range","map",a,b)
def meet(a,b):
    return op(a.kind+"_intersect",a.kind,a,b)
def minus(a,b):
    return op(a.kind+"_subtract",a.kind,a,b)

F = [(a,b) for a,b in product(range(1,5),repeat=2) if b not in (a,5-a)]
D = [(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1)]
weights = ((1,0),(0,1),(0,-1),(-1,0))
def base_h(f,i,s):
    p,q = f
    return [(i-r)//4+(v-s)//4+1 for r,v in enumerate((p,q,5-q,5-p),1)]
@lru_cache(None)
def templates(c):
    A = [dict() for g in D]
    for i,s,m in product(range(1,5),repeat=3):
        h = base_h(c,i,s)
        ix = ((i-1)*4+s-1)*4+m-1
        for S in combinations(range(4),m):
            g = tuple(sum(weights[r][j] for r in S) for j in (0,1))
            C0 = sum(h[r] for r in S)
            d = A[D.index(g)]
            d[ix] = max(C0,d.get(ix,C0))
    return tuple(tuple(d.items()) for d in A)

def lin(coeff, names):
    terms = [str(coeff[0])] if coeff[0] else []
    for c,v in zip(coeff[1:],names):
        if c:
            terms.append(("+" if c>0 else "-")+
                         ("" if abs(c)==1 else str(abs(c))+"*")+v)
    s = "".join(terms) or "0"
    return s.lstrip("+")
def add(x,y):
    return tuple(a+b for a,b in zip(x,y))
def scaled(s,x):
    return tuple(s*a for a in x)
def maximal(c,U,V):
    return [U+" <= -1",V+" >= "+str(int(c[1]<3))]
def conditions(clauses):
    return " and ".join(clauses) or "1=1"

# In a signed chamber write the larger absolute translation as m+n
# and the smaller as n. Split a wall layer only when two heights
# cannot be ordered coefficientwise on the whole remaining cone.
@lru_cache(None)
def charts(c, par):
    ans = []
    for sx,sy in ([(-1,1)] if par else product((-1,1),repeat=2)):
        for rev in (0,1):
            M = (0,sx,-sy) if not rev else (0,-sx,sy)
            N = (0,0,sy) if not rev else (0,sx,0)
            uv = ((sx,sx),(0,sy)) if not rev else ((0,sx),(sy,sy))
            def visit(m,n,fm,fn):
                slopes = []
                for i,j in weights:
                    a = i*uv[0][0]+j*uv[1][0]
                    b = i*uv[0][1]+j*uv[1][1]
                    slopes.append((a*m+b*n,a*fm,b*fn))
                H = []
                for i,s in product(range(1,5),repeat=2):
                    h = sorted((add(v,(h0,0,0)) for v,h0 in
                                zip(slopes,base_h(c,i,s))),reverse=True)
                    for a,b in zip(h,h[1:]):
                        if a[1]<b[1]:
                            assert fm and m<8
                            visit(m,n,False,fn)
                            visit(m+1,n,True,fn)
                            return
                        if a[2]<b[2]:
                            assert fn and n<8
                            visit(m,n,fm,False)
                            visit(m,n+1,fm,True)
                            return
                    hsum=(0,0,0)
                    for row in h:
                        hsum=add(hsum,row)
                        H.append(hsum)
                guard = [lin(M,"UV")+(" >= " if fm else " = ")+str(m),
                         lin(N,"UV")+(" >= " if fn else " = ")+str(n)]
                if par:
                    guard.extend(maximal(c,"U","V"))
                ans.append((tuple(guard),tuple(H),m,n,M,N))
            visit(0,0,True,True)
    return tuple(ans)

@lru_cache(None)
def bounds(chart, xc):
    _,H,m,n,M,N=chart
    rows=[]
    for g,items in zip(D,templates(xc)):
        candidates={add(H[ix],(-c,0,0)) for ix,c in items}
        for e in sorted(candidates):
            if any(other!=e and all(a<=b for a,b in zip(other,e))
                   for other in candidates):
                continue
            c,a,b=e
            rhs=add((c-a*m-b*n,0,0),add(scaled(a,M),scaled(b,N)))
            if g==(0,0) and rhs[1:]==(0,0) and rhs[0]>=0:
                continue
            rows.append((g,rhs))
    return rows

# Translation coordinates of each reflected finite part, in (X,Y,K).
X,Y,K=(0,1,0,0),(0,0,1,0),(0,0,0,1)
def rays(c):
    a,b=c
    return (((5-a,b),add(scaled(-1,X),K),Y),
            ((a,5-b),X,add(scaled(-1,Y),K)),
            ((b,a),add(Y,K),add(X,scaled(-1,K))),
            ((5-b,5-a),add(scaled(-1,Y),K),add(scaled(-1,X),K)))
def inequalities(chart,c,r=X,s=Y):
    return [lin(add(scaled(i,r),scaled(j,s)),"XYK")+" <= "+lin(rhs,"UV")
            for (i,j),rhs in bounds(chart,c)]
@lru_cache(None)
def order(wc,xc,par):
    branches=[]
    for chart in charts(wc,par):
        gs=list(chart[0])+inequalities(chart,xc)
        if par:
            gs+=maximal(xc,"X","Y")
        branches.append("[U,V] -> [X,Y] : "+conditions(gs))
    return co(read("map","{ "+"; ".join(branches)+" }"))

def aff(expr,guard=None):
    return read("pw_aff","{ [U,V,X,Y] -> [("+expr+")]"+
                (" : "+guard if guard else "")+" }")
def pa(name,*args):
    return op("pw_aff_"+name,"pw_aff",*args)
@lru_cache(None)
def length(wc):
    a,b=wc
    rows=[((2*a-1)//4,2,0),((2*b-1)//4,0,2),
          ((a-b)//4+1,1,-1),((a+b-1)//4,1,1)]
    parts=[pa("max",aff(lin(t,"UV")),aff(lin(scaled(-1,t),"UV"))) for t in rows]
    return pa("add",pa("add",parts[0],parts[1]),pa("add",parts[2],parts[3]))

def regions(wc,xc,par):
    zero=positive=None
    for chart in charts(wc,par):
        gs=list(chart[0])+inequalities(chart,xc)
        if par:
            gs+=maximal(xc,"X","Y")
        dom=read("set","{ [U,V,X,Y] : "+conditions(gs)+" }")
        if dom.empty():
            continue
        defect=pa("neg",pa("intersect_domain",length(wc),dom))
        for rc,r,s in rays(xc):
            line=read("map","{ [U,V,X,Y] -> [K] : "+
                      conditions(gs+inequalities(chart,rc,r,s))+" }")
            if line.empty():
                continue
            lo=op("map_dim_min","pw_aff",line,ints=(0,))
            hi=op("map_dim_max","pw_aff",line,ints=(0,))
            width=pa("add",pa("sub",hi,lo),aff("1"))
            defect=co(pa("union_add",defect,width))
        zs=op("pw_aff_zero_set","set",defect)
        ps=op("pw_aff_pos_set","set",defect)
        assert minus(dom,union(zs,ps)).empty(), ("negative defect",wc,xc)
        zero=union(zero,asmap(zs))
        positive=union(positive,asmap(ps))
    empty=lambda:read("map","{ [U,V] -> [X,Y] : 1=0 }")
    zero=co(zero) if zero else empty()
    positive=co(positive) if positive else empty()
    O=order(wc,xc,par)
    assert minus(O,union(zero,positive)).empty() and meet(zero,positive).empty()
    return zero,positive

def filename(w,x,par,kind):
    return home/("s%d_%d%d_%d%d_%s.isl"%(int(par),*w,*x,kind))
def getregions(w,x,par):
    paths=[filename(w,x,par,k) for k in ("zero","pos")]
    if all(p.is_file() for p in paths):
        return tuple(read("map",p.read_text()) for p in paths)
    pair=regions(w,x,par)
    for p,o in zip(paths,pair):
        p.write_text(o.text())
    return pair

def below_positive(w,par):
    P={z:getregions(w,z,par)[1] for z in F}
    for x in F:
        Z=getregions(w,x,par)[0]
        bad=None
        for z in F:
            bad=union(bad,meet(Z,compose(P[z],order(z,x,par))))
        yield x,co(bad)
'''
(work/"engine.py").write_text(src)
import sys
sys.path.insert(0,str(work))
import engine as e
w=(1,2)
print("Unbounded maximal-top chamber counts:",[(c,len(e.charts(c,True))) for c in e.F],flush=True)
start=time.monotonic()
for x in e.F:
    Z,P=e.getregions(w,x,True)
    print("Unbounded w finite part",w,"x finite part",x,
          "serialized zero/positive relation sizes",len(Z.text()),len(P.text()),
          "elapsed",round(time.monotonic()-start,2),flush=True)
for x,B in e.below_positive(w,True):
    print("zero x below positive z:",w,x,"EMPTY" if B.empty() else B.text()[:1200],flush=True)
```
