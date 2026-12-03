```python
import ctypes as C, ctypes.util, itertools as it, time, hashlib
from collections import Counter, defaultdict
from functools import lru_cache

start=time.monotonic()
lib=C.CDLL(ctypes.util.find_library("isl"))
P=C.c_void_p
@lru_cache(None)
def fn(name,restype,*args):
    f=getattr(lib,"isl_"+name)
    f.restype=restype
    f.argtypes=args
    return f
ctx=fn("ctx_alloc",P)()
class Obj:
    def __init__(self,t,p):
        if not p: raise RuntimeError("null ISL "+t)
        self.t,self.p=t,p
    def cp(self): return fn(self.t+"_copy",P,P)(self.p)
    def __del__(self): fn(self.t+"_free",P,P)(self.p)
def read(t,s):
    p=fn(t+"_read_from_str",P,P,C.c_char_p)(ctx,s.encode())
    if not p: raise ValueError(s)
    return Obj(t,p)
def op(name,t,*args):
    return Obj(t,fn(name,P,*([P]*len(args)))(*(x.cp() for x in args)))
def so(s,*x): return op("set_"+s,"set",*x)
def po(s,*x): return op("pw_aff_"+s,"pw_aff",*x)
def coal(s): return so("coalesce",s)
def empty(s):
    v=fn("set_is_empty",C.c_int,P)(s.p)
    assert v>=0
    return bool(v)
def eq(x,y):
    v=fn("set_is_equal",C.c_int,P,P)(x.p,y.p)
    assert v>=0
    return bool(v)
def sample(s):
    p=op("set_sample_point","point",s)
    return fn("point_to_str",C.c_char_p,P)(p.p).decode()
def aset(s): return read("set","[v,d] -> { [a,b] : "+s+" }")
def pa(s): return read("pw_aff","[v,d] -> { [a,b] -> [("+s+")] }")
zero_set=aset("0=1")
zero_aff=pa("0")

H=tuple((a,b) for a,b in it.product(range(1,5),repeat=2) if b not in (a,5-a))
O=tuple(it.product((1,-1),(1,-1),(False,True)))
N=((1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1),(0,0))
def part(x): return tuple((u-1)%4+1 for u in x)
def trans(x): return tuple((u-1)//4 for u in x)
def orient(p,u,v):
    s,t,swap=p
    return (s*v,t*u) if swap else (s*u,t*v)
def rows(h):
    A,B=h
    win=(A,B,5-B,5-A)
    coeff=(N[0],N[2],N[3],N[1])
    out=[]
    for i,r,j in it.product(range(1,5),range(4),range(1,5)):
        c=[1+(v-r)//4-int(p>=i) for p,v in enumerate(win)]
        row=[]
        for S in it.combinations(range(4),j):
            n=tuple(sum(coeff[p][k] for p in S) for k in (0,1))
            row.append((N.index(n),sum(c[p] for p in S)))
        out.append(row)
    return out
R={h:rows(h) for h in H}
def length(x):
    A,B=x
    return sum(abs(1+t//4) for t in (2*A-5,2*B-5,A-B,A+B-5))
def chart(h,p,V,D):
    a,b=orient(p,V+D,V)
    va,vb=orient(p,1,1); da,db=orient(p,1,0)
    ranks=[]
    for row in R[h]:
        lines=[(m*a+n*b+c,m*va+n*vb,m*da+n*db)
               for i,c in row for m,n in (N[i],)]
        b0,sv,sd=map(max,zip(*lines))
        assert any(z[0]==b0 and (V<2 or z[1]==sv) and (D<2 or z[2]==sd)
                   for z in lines)
        ranks.append((sv,sd,b0-sv*V-sd*D))
    tab=[]
    for g in H:
        bnd={}
        for row,(sv,sd,r) in zip(R[g],ranks):
            for i,c in row:
                key=(i,sv,sd)
                if key not in bnd or bnd[key]>r-c: bnd[key]=r-c
        tab.append(tuple(sorted(bnd.items())))
    A,B=h[0]+4*a,h[1]+4*b
    Vsl=(2*va,2*vb,va-vb,va+vb); Dsl=(2*da,2*db,da-db,da+db)
    assert sum(map(abs,Vsl))==6 and sum(map(abs,Dsl))==4
    for z,sv,sd in zip((1+t//4 for t in (2*A-5,2*B-5,A-B,A+B-5)),Vsl,Dsl):
        signs=(z,sv if V==2 else 0,sd if D==2 else 0)
        assert min(signs)>=0 or max(signs)<=0
    return length((A,B))-6*V-4*D,tuple(tab)

def rectangles(h,p):
    entries={(i,j):chart(h,p,i,j) for i,j in it.product(range(3),repeat=2)}
    while entries:
        i,j=min(entries); value=entries[i,j]
        J=j
        while J<2 and entries.get((i,J+1))==value: J+=1
        I=i
        while I<2 and all(entries.get((I+1,t))==value for t in range(j,J+1)): I+=1
        for x,y in it.product(range(i,I+1),range(j,J+1)): del entries[x,y]
        yield (i,I,j,J),value

# Group charts even across top residues/orientations only if their full
# eight-residue inequality tables, lengths, and parameter rectangles agree.
groups=defaultdict(list)
for h,p in it.product(H,O):
    for rect,val in rectangles(h,p): groups[rect,val].append((h,p))
print("576 elementary charts ->",sum(map(len,groups.values())),"rectangles ->",
      len(groups),"distinct exact queries",flush=True)

def form(v,d,a,b,c):
    return ("".join(("%+d"%u)+s for u,s in zip((v,d,a,b,c),"vdab ") if u).strip()
            or "0").lstrip("+")
def refbase(h,f):
    A,B=h
    return ((5-A,B),(A,5-B),(B,A),(5-B,5-A))[f]
step=((1,0),(0,1),(1,-1),(1,1))
matrix=(((-1,0),(0,1)),((1,0),(0,-1)),((0,1),(1,0)),((0,-1),(-1,0)))
def minimum(ls): return ls[0] if len(ls)==1 else "min("+",".join(ls)+")"
def count(g,f,tab,I):
    h=refbase(g,f)
    (aa,ab),(ba,bb)=matrix[f]; da,db=step[f]
    U=[]; M=[]; para=[]
    for (i,S,T),c in tab[H.index(h)]:
        m,n=N[i]; slope=m*da+n*db
        e=form(S,T,-m*aa-n*ba,-m*ab-n*bb,c)
        if not slope: para.append("("+e+")>=0")
        else:
            assert abs(slope)<=2
            q=e if abs(slope)==1 else "floor(("+e+")/2)"
            (U if slope>0 else M).append(q)
    Q=so("intersect",I,aset(" and ".join(para)))
    A=po("intersect_domain",pa("max(0,("+minimum(U)+")+("+minimum(M)+")+1)"),Q)
    B=po("intersect_domain",zero_aff,so("subtract",I,Q))
    return po("coalesce",po("union_add",A,B))
@lru_cache(None)
def back(g,f):
    A,B=f"({g[0]}+4a)",f"({g[1]}+4b)"
    h=refbase(g,f)
    Y,Z=f"({h[0]}+4i)",f"({h[1]}+4j)"
    base=(f"(5-{A})",f"(5-{B})",B,f"(5-{B})")[f]
    t=(Y,Z,Y,Y)[f]; x=(A,B,A,A)[f]
    same=(f"{Z}={B}",f"{Y}={A}",f"{Y}+{Z}={A}+{B}",f"{Y}-{Z}={A}-{B}")[f]
    cond=f"{same} and (({t}>{x} and {t}>={base}) or ({t}<{x} and {t}<{base}))"
    return h,read("map","[v,d] -> { [i,j] -> [a,b] : "+cond+" }")
def pred(g,Z,I):
    out=zero_set
    for f in range(4):
        h,M=back(g,f)
        if not empty(Z[h]): out=so("union",out,so("apply",Z[h],M))
    return coal(so("intersect",I,out))

# Independently compare ISL's actual I, positive set, and one-step shadow
# with the folded Coxeter subword/deletion graph through top length 9.
def gen(x,s):
    A,B=x
    return ((1-A,B),(B,A),(A,5-B))[s]
def small(limit):
    E=(1,2); words={E:()}; layer=[E]
    for _ in range(limit):
        new=[]
        for x in layer:
            for s in range(3):
                y=gen(x,s)
                if y not in words: words[y]=words[x]+(s,); new.append(y)
        layer=new
    down={}; ideals={}
    for x,word in words.items():
        assert length(x)==len(word)
        I={E}; D=set()
        for s in word: I|={gen(y,s) for y in I}
        for k in range(len(word)):
            y=E
            for s in word[:k]+word[k+1:]: y=gen(y,s)
            D.add(y)
        assert len(D)==len(word)
        down[x]=D; ideals[x]=I
    out=defaultdict(list)
    for w,I in ideals.items():
        upward={x:set() for x in I}
        for y in I:
            for x in down[y]: upward[x].add(y)
        positive={x for x in I if len(down[x])+len(upward[x])>length(w)}
        detected=positive|{x for x in I if positive & upward[x]}
        a,b=trans(w); v=min(abs(a),abs(b)); d=max(abs(a),abs(b))-v
        p=next(p for p in O if orient(p,v+d,v)==(a,b))
        out[part(w),p].append((v,d,I,positive,detected))
    return out
smalltops=small(9)
stats=Counter()
def check_small(rect,cases,I,Z,S):
    i,Imax,j,Jmax=rect
    for h,p in cases:
        for v,d,*expected in smalltops[h,p]:
            if not(i<=min(2,v)<=Imax and j<=min(2,d)<=Jmax): continue
            fix=f"v={v} and d={d}"
            slice_=aset(fix)
            for X,Y in zip((I,Z,S),expected):
                by=defaultdict(list)
                for x in Y: by[part(x)].append(trans(x))
                for g in H:
                    coords=by[g]
                    target=aset(fix+" and ("+" or ".join(f"(a={a} and b={b})" for a,b in coords)+")") if coords else zero_set
                    assert eq(so("intersect",X[g],slice_),target),(h,p,v,d,g)
            stats["small tops"]+=1; stats["small pairs"]+=len(expected[0])

def solve(rect,val,cases):
    i,Imax,j,Jmax=rect; l,tab=val
    cond=[f"v>={i}",f"d>={j}"]
    if Imax<2: cond.append(f"v<={Imax}")
    if Jmax<2: cond.append(f"d<={Jmax}")
    I={}; Z={}; L=pa(form(6,4,0,0,l))
    for g,cs in zip(H,tab):
        cond1=cond+[form(S,T,-N[n][0],-N[n][1],c)+">=0" for (n,S,T),c in cs]
        I[g]=coal(aset(" and ".join(cond1)))
        if empty(I[g]): Z[g]=zero_set; continue
        deg=count(g,0,tab,I[g])
        for f in range(1,4): deg=po("coalesce",po("add",deg,count(g,f,tab,I[g])))
        assert empty(op("pw_aff_lt_set","set",deg,L)),("negative defect",rect,cases,g)
        Z[g]=coal(op("pw_aff_gt_set","set",deg,L))
    S={g:coal(so("union",Z[g],pred(g,Z,I[g]))) for g in H}
    check_small(rect,cases,I,Z,S)
    marked=False
    for g in H:
        if not empty(so("subtract",S[g],Z[g])): marked=True
        undetected=so("subtract",I[g],S[g])
        if not empty(undetected):
            bad=pred(g,S,undetected)
            if not empty(bad):
                print("MODEL",cases[0],"start residue",g,"parameters v,d; a,b",sample(bad),flush=True)
                return False
    stats["queries with some zero start detecting positive"]+=marked
    stats["rectangles UNSAT"]+=len(cases)
    stats["elementary charts UNSAT"]+=len(cases)*(Imax-i+1)*(Jmax-j+1)
    return True

for k,((rect,val),cases) in enumerate(groups.items(),1):
    if not solve(rect,val,cases): break
    if k%40==0:
        print("UNSAT queries",k,"/",len(groups),"s",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>273:
        print("time stop after query",k,flush=True)
        break
else:
    assert stats["elementary charts UNSAT"]==576
    assert stats["small tops"]==sum(map(len,smalltops.values()))
    print("ALL FINITE PARTS UNSAT",flush=True)
print(dict(stats),"seconds",round(time.monotonic()-start,2))
```
