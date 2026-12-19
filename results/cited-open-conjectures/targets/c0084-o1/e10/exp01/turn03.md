```python
import ctypes as C, ctypes.util, itertools as it, time
from functools import lru_cache

lib=C.CDLL(ctypes.util.find_library("isl"))
ptr=C.c_void_p
def fn(name,ret,*args):
    f=getattr(lib,"isl_"+name)
    f.restype=ret; f.argtypes=args
    return f
ctx=fn("ctx_alloc",ptr)()
@lru_cache(None)
def api(name,n):
    return fn(name,ptr,*([ptr]*n))
class Obj:
    def __init__(self,t,p):
        if not p: raise RuntimeError("ISL returned null: "+t)
        self.t,self.p=t,p
    def __del__(self):
        api(self.t+"_free",1)(self.p)
    def cp(self):
        return api(self.t+"_copy",1)(self.p)
def read(t,s):
    p=fn(t+"_read_from_str",ptr,ptr,C.c_char_p)(ctx,s.encode())
    if not p: raise ValueError(s)
    return Obj(t,p)
def op(name,t,*args):
    return Obj(t,api(name,len(args))(*(a.cp() for a in args)))
def sop(name,*args):
    return op("set_"+name,"set",*args)
def aff(name,*args):
    return op("pw_aff_"+name,"pw_aff",*args)
def coal(s): return sop("coalesce",s)
def empty(s):
    v=fn("set_is_empty",C.c_int,ptr)(s.p)
    assert v>=0
    return bool(v)
def pieces(s): return fn("set_n_basic_set",C.c_int,ptr)(s.p)
def sample(s):
    p=op("set_sample_point","point",s)
    return fn("point_to_str",C.c_char_p,ptr)(p.p).decode()

H=[(a,b) for a,b in it.product(range(1,5),repeat=2) if b not in (a,5-a)]
N=((1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1),(0,0))
@lru_cache(None)
def rows(h):
    A,B=h
    win=(A,B,5-B,5-A); coeff=(N[0],N[2],N[3],N[1])
    out=[]
    for i,r,j in it.product(range(1,5),range(4),range(1,5)):
        c=[1+(v-r)//4-int(p>=i) for p,v in enumerate(win)]
        row=[]
        for S in it.combinations(range(4),j):
            n=tuple(sum(coeff[p][k] for p in S) for k in (0,1))
            row.append((N.index(n),sum(c[p] for p in S)))
        out.append(row)
    return out
def orient(p,u,v):
    s,t,swap=p
    return (s*v,t*u) if swap else (s*u,t*v)
def length(A,B):
    return sum(abs(1+t//4) for t in (2*A-5,2*B-5,A-B,A+B-5))
def chart(h,p,V,D,cap=2):
    a,b=orient(p,V+D,V)
    va,vb=orient(p,1,1); da,db=orient(p,1,0)
    ranks=[]
    for row in rows(h):
        Z=[(m*a+n*b+c,m*va+n*vb,m*da+n*db)
           for i,c in row for m,n in [N[i]]]
        R,S,T=map(max,zip(*Z))
        assert any(z[0]==R and (V<cap or z[1]==S) and (D<cap or z[2]==T) for z in Z)
        ranks.append((R,S,T))
    tab=[]
    for g in H:
        C0={}
        for row,(R,S,T) in zip(rows(g),ranks):
            for i,c in row:
                key=(i,S,T)
                C0[key]=min(C0.get(key,10**5),R-c-S*V-T*D)
        tab.append(tuple(sorted(C0.items())))
    A,B=h[0]+4*a,h[1]+4*b
    for z,sv,sd in zip((1+t//4 for t in (2*A-5,2*B-5,A-B,A+B-5)),
                       (2*va,2*vb,va-vb,va+vb),(2*da,2*db,da-db,da+db)):
        l=[z,sv if V==cap else 0,sd if D==cap else 0]
        assert min(l)>=0 or max(l)<=0
    return length(A,B)-6*V-4*D,tuple(tab)

def forms(cf):
    terms=[]
    for c,x in zip(cf,("v","d","a","b","")):
        if c: terms.append(("%+d"%c)+x)
    return ("".join(terms) or "0").lstrip("+")
def aset(cond):
    return read("set","[v,d] -> { [a,b] : "+cond+" }")
def pa(expr):
    return read("pw_aff","[v,d] -> { [a,b] -> [("+expr+")] }")
def ref(A,B,f):
    return ((5-A,B),(A,5-B),(B,A),(5-B,5-A))[f]
step=((1,0),(0,1),(1,-1),(1,1))
def residues(A,B): return ((A-1)%4+1,(B-1)%4+1)
def minimum(ls):
    assert ls
    return ls[0] if len(ls)==1 else "min("+",".join(ls)+")"
def direction_count(h,f,tab,I):
    A,B=ref(*h,f)
    g=residues(A,B)
    ea,eb=(A-1)//4,(B-1)//4
    (aa,ab),(ba,bb)=(((-1,0),(0,1)),((1,0),(0,-1)),
                      ((0,1),(1,0)),((0,-1),(-1,0)))[f]
    da,db=step[f]
    U=[]; M=[]; para=[]
    for (i,S,T),c in tab[H.index(g)]:
        m,n=N[i]; slope=m*da+n*db
        e=forms((S,T,-m*aa-n*ba,-m*ab-n*bb,c-m*ea-n*eb))
        if not slope: para.append("("+e+")>=0")
        else:
            q=e if abs(slope)==1 else "floor(("+e+")/2)"
            (U if slope>0 else M).append(q)
    Q=sop("intersect",I,aset(" and ".join(para)))
    A=aff("intersect_domain",pa("max(0,("+minimum(U)+")+("+minimum(M)+")+1)"),Q)
    B=aff("intersect_domain",pa("0"),sop("subtract",I,Q))
    return aff("coalesce",aff("union_add",A,B))

@lru_cache(None)
def backmap(h,f):
    # Input is y, output is x. Eliminate the right-reflection parameter k.
    A,B=f"({h[0]}+4a)",f"({h[1]}+4b)"
    A0,B0=ref(*h,f)
    g=residues(A0,B0)
    Y,Z=f"({g[0]}+4i)",f"({g[1]}+4j)"
    base=(f"(5-{A})",f"(5-{B})",B,f"(5-{B})")[f]
    t=(Y,Z,Y,Y)[f]; x=(A,B,A,A)[f]
    same=(f"{Z}={B}",f"{Y}={A}",f"{Y}+{Z}={A}+{B}",f"{Y}-{Z}={A}-{B}")[f]
    cond=f"{same} and (({t}>{x} and {t}>={base}) or ({t}<{x} and {t}<{base}))"
    return g,read("map","[v,d] -> { [i,j] -> [a,b] : "+cond+" }")
def pred(h,Z,I):
    out=aset("0=1")
    for f in range(4):
        g,M=backmap(h,f)
        if not empty(Z[g]):
            out=sop("union",out,sop("apply",Z[g],M))
    return coal(sop("intersect",I,out))

def run(h,p,V,D,cap=2):
    st=time.monotonic()
    l,tab=chart(h,p,V,D,cap)
    vc=">=" if V==cap else "="
    dc=">=" if D==cap else "="
    interval={}; pos={}
    for g,cs in zip(H,tab):
        cond=[f"v{vc}{V}",f"d{dc}{D}"]
        for (i,S,T),c in cs:
            m,n=N[i]; cond.append(forms((S,T,-m,-n,c))+">=0")
        I=interval[g]=coal(aset(" and ".join(cond)))
        if empty(I): pos[g]=I; continue
        deg=direction_count(g,0,tab,I)
        for f in range(1,4):
            deg=aff("coalesce",aff("add",deg,direction_count(g,f,tab,I)))
        pos[g]=coal(op("pw_aff_gt_set","set",deg,pa(forms((6,4,0,0,l)))))
    print("positive pieces",sum(map(pieces,pos.values())),"sec",round(time.monotonic()-st,2),flush=True)
    # P plus its one-step downward reflection shadow must be a lower ideal.
    # A two-step predecessor outside this set is exactly a lookup failure.
    det={g:coal(sop("union",pos[g],pred(g,pos,interval[g]))) for g in H}
    for g in H:
        undet=sop("subtract",interval[g],det[g])
        if empty(undet): continue
        bad=pred(g,det,undet)
        if not empty(bad):
            print("MODEL (top residue,orientation,start residue; v,d,a,b)",h,p,g,sample(bad),flush=True)
            return False
    print("UNSAT",h,p,V,D,"sec",round(time.monotonic()-st,2),flush=True)
    return True

for V,D in ((0,0),(2,2),(0,2),(2,0)):
    if not run((1,2),(1,1,False),V,D): break
```
