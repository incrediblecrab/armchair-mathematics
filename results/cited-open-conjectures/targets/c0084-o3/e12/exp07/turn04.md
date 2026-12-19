```python
import ctypes as C, ctypes.util, hashlib, itertools as it, json, time
from functools import lru_cache
import numpy as np

E=(1,2,3); O=(0,0,0)
S=((-2,-1,3),(2,1,3),(1,3,2),(1,2,-3))
B=((1,1,0),O,O,O); N=((-1,-1,0),(1,-1,0),(0,1,-1),(0,0,1))
def act(h,v): return tuple(v[k-1] if k>0 else -v[-k-1] for k in h)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def positive(r): return next(x for x in r if x)>0
F=sorted(tuple(a*b for a,b in zip(p,s)) for p in it.permutations(E) for s in it.product((-1,1),repeat=3))
ix={h:i for i,h in enumerate(F)}
roots=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]
cor=[tuple(x*(2 if dot(r,r)==1 else 1) for x in r) for r in roots]
reflect=[tuple((i+1)-d[i]*dot(r,E) for i in range(3)) for r,d in zip(roots,cor)]
assert all(f in F for f in reflect)
neg={h:tuple(int(not positive(act(next(g for g in F if act(h,g)==E),r))) for r in roots) for h in F}
def length(p,h): return sum(abs(dot(r,p)-e) for r,e in zip(roots,neg[h]))
@lru_cache(None)
def word(p,h):
    if (p,h)==(O,E): return ()
    for s in range(4):
        n=act(h,N[s]); k=int(s==0)-dot(p,n)
        if k<0 or (k==0 and not positive(n)):
            return word(add(p,act(h,B[s])),act(h,S[s]))+(s,)
    raise AssertionError
def step(p,h,s): return add(p,act(h,B[s])),act(h,S[s])
def ideal(p,h,filtered):
    w=word(p,h); assert len(w)==length(p,h)
    st={(O,E)}
    for s in w:
        ns=set()
        for q,f in st:
            a,g=step(q,f,s)
            if not filtered or length(a,g)>length(q,f): ns.add((a,g))
        st |= ns
    return st
V=[tuple(t*int(i==j) for i in range(3)) for j in range(3) for t in (-2,2)]
def pad(st): return {(add(p,v),h) for p,h in st for v in V}
normals=tuple(r for r in it.product((-1,0,1),repeat=3) if any(r))
ni={r:i for i,r in enumerate(normals)}
signs=list(it.product((-1,1),repeat=3))
def family(n):
    return [((0,-2*n,0),(1,2,-3)),
            ((2-2*n,-1,-1),(-3,2,1)),((0,1-2*n,-1),(-3,2,1)),
            ((1,1-2*n,0),(3,2,-1)),((2*n-1,-1,0),(3,2,-1))]

lib=C.CDLL(ctypes.util.find_library("isl"))
vp=C.c_void_p
def bind(name,ret,*args):
    f=getattr(lib,"isl_"+name); f.restype=ret; f.argtypes=list(args); return f
ctx=bind("ctx_alloc",vp)()
def parse(kind,s): return bind(kind+"_read_from_str",vp,vp,C.c_char_p)(ctx,s.encode())
def need(x):
    if not x: raise RuntimeError("libisl returned NULL")
    return x
def call(name,*p): return need(bind(name,vp,*([vp]*len(p)))(*p))
def cp(kind,x): return call(kind+"_copy",x)
def free(kind,x): bind(kind+"_free",vp,vp)(x)
def flag(name,*p):
    v=bind(name,C.c_int,*([vp]*len(p)))(*p)
    assert v in (0,1); return bool(v)
def lin(a,vs=("x","y","z")):
    return "("+"".join(("+" if k>0 else "-")+str(abs(k))+"*"+x for k,x in zip(a,vs) if k).lstrip("+")+")" if any(a) else "0"
def simple(c):
    # For integer coordinates, average the two bounding, higher-support normals.
    keep=[]
    for r,val in zip(normals,c):
        if any((c[ni[r[:i]+(1,)+r[i+1:]]]+c[ni[r[:i]+(-1,)+r[i+1:]]])//2<=val
               for i in range(3) if r[i]==0): continue
        keep.append((r,val))
    return keep
def fmt_constraints(c,v):
    return " and ".join(f"{lin(r)} <= 2*n + ({k+dot(r,v)})" for r,k in simple(c))
def shape(c,v,m):
    return need(parse("set","{ [n,x,y,z] : n >= %d and (x+y+z) mod 2 = 0 and %s }"%(m,fmt_constraints(c,v))))
symmap=[[ni[act(f,r)] for r in normals] for f in F]
verified={}
def verify_recurrence(c,m):
    key=(min(tuple(c[j] for j in perm) for perm in symmap),m)
    if key in verified: return
    target=shape(tuple(x+2 for x in c),O,m)
    union=None
    for v in V:
        z=shape(c,v,m)
        union=z if union is None else call("set_union",union,z)
    assert flag("set_is_equal",target,union),("hull failed at unbounded padding",c,m)
    free("set",target); free("set",union); verified[key]=True

t0=time.monotonic(); tables=[]; bases=[]
for k in range(5):
    m=2
    a=ideal(*family(m)[k],True)
    while True:
        g,h=family(m)[k]; p,_=family(m+1)[k]
        v=tuple(y-x for x,y in zip(g,p))
        # A fixed length-10 translation is appended on the right, with
        # length-additivity for every n>=m by the nine absolute-value slopes.
        assert v in V and length(v,E)==10
        assert all((dot(r,g)-e)*dot(r,v)>=0 for r,e in zip(roots,neg[h]))
        b=ideal(*family(m+1)[k],False)
        if pad(a)==b: break
        m+=1; a=b
        assert m<=4
    assert a==ideal(*family(m)[k],False)
    ctab=[]
    pts=np.array([p for p in it.product(range(-2*m-4,2*m+5),repeat=3) if sum(p)%2==0],dtype=int)
    vals=pts@np.array(normals).T
    for h in F:
        centers={p for p,j in a if j==h}
        assert centers
        hi=tuple(max(dot(p,r) for p in centers) for r in normals)
        assert max(hi[ni[s]] for s in signs)<=2*m+4
        assert {tuple(row) for row in pts[np.all(vals<=np.array(hi),axis=1)]}==centers
        c=tuple(x-2*m for x in hi)
        verify_recurrence(c,m)
        ctab.append(c)
    tables.append(ctab); bases.append(m)
    print("unbounded hull proved",k,"base",m,"seed sizes",len(a),len(b),
          "facet counts",sorted({len(simple(c)) for c in ctab}),"offset range",
          (min(map(min,ctab)),max(map(max,ctab))),"distinct ISL inductions",len(verified),flush=True)

m0=max(bases); print("five-table SHA256",hashlib.sha256(json.dumps(tables,separators=(",",":")).encode()).hexdigest())
# All main-top orientations contain the even lattice octahedron of radius 2n-C0.
# At p inside it, counting those nine complete line fibers gives the rigorous
# lower bound d >= 9*(2n-C0+1)-4*||p||_1. Hence only bounded even slacks
# 2n-||p||_1 need symbolic zero tests. The same ball argument checks that
# the proposed union of four principal ideals also contains the deep interior.
C0=2*((max(0,-min(map(min,tables[0])))+1)//2)
Cgen=min(2*((max(0,-min(map(min,t)))+1)//2) for t in tables[1:])
lower=-max(c[ni[s]] for c in tables[0] for s in signs)
slacks=[s for s in range(lower,max(Cgen,C0,(9*C0-8)//4+1)+1) if s%2==0]
print("even inner radii offsets: main and best generator",C0,Cgen,
      "boundary slacks to test",slacks,flush=True)

# Exact piecewise-affine degree on an unbounded slack/orthant sector.
# p=sigma*(x,y,z), x,y,z>=0, 2n=x+y+z+s. A mirror changes p by u*d;
# the admissible u are all integers in ONE interval (or none), by the hull.
fac=[[simple(row) for row in table] for table in tables]
def constraints(facets,sg,s,d=O):
    parts=[]
    for r,k in facets:
        a=tuple(r[i]*sg[i]-1 for i in range(3))
        parts.append(f"{lin(a+(dot(r,d),),('x','y','z','u'))} <= {s+k}")
    return " and ".join(parts)
def domain(i,sg,s,table):
    return ("x>=0 and y>=0 and z>=0 and (x+y+z) mod 2=0 and x+y+z+"
            f"({s}) >= {2*m0} and "+constraints(fac[table][i],sg,s))
def sector(i,sg,s):
    dom=domain(i,sg,s,0)
    def setdom(d): return need(parse("set","{ [x,y,z] : "+d+" }"))
    ds=setdom(dom)
    if flag("set_is_empty",ds): free("set",ds); return (0,0,0)
    cost=need(parse("pw_aff","{ [x,y,z] -> [(-5*(x+y+z+("+str(s)+"))-1)] : "+dom+" }"))
    for ref,d in zip(reflect,cor):
        j=ix[act(ref,F[i])]
        mm=need(parse("map","{ [x,y,z] -> [u] : "+dom+" and "+constraints(fac[0][j],sg,s,d)+" }"))
        mn=need(bind("map_dim_min",vp,vp,C.c_int)(cp("map",mm),0))
        mx=need(bind("map_dim_max",vp,vp,C.c_int)(mm,0))
        dist=call("pw_aff_sub",mx,mn)
        one=need(bind("val_int_from_si",vp,vp,C.c_long)(ctx,1))
        count=call("pw_aff_add_constant_val",dist,one)
        cost=call("pw_aff_coalesce",call("pw_aff_union_add",cost,count))
    ps=call("pw_aff_pos_set",cp("pw_aff",cost))
    zs=call("pw_aff_zero_set",cost)
    everything=call("set_union",cp("set",ps),cp("set",zs))
    assert flag("set_is_equal",everything,ds)
    gs=None
    for j in range(1,5):
        dset=setdom(domain(i,sg,s,j))
        gs=dset if gs is None else call("set_union",gs,dset)
    incl=flag("set_is_subset",ps,gs)
    zinside=call("set_intersect",cp("set",zs),cp("set",gs))
    if not incl: print("PROPOSED GENERATORS MISS POSITIVITY",F[i],sg,s,flush=True)
    ct=(int(incl),int(not flag("set_is_empty",ps)),int(not flag("set_is_empty",zinside)))
    for z in [ds,everything,gs,zinside,ps,zs]: free("set",z)
    return ct

print("symbolic pilot starting at elapsed",round(time.monotonic()-t0,2),flush=True)
for h in (E,(-3,2,1),(3,2,-1)):
    for s in slacks:
        got=[sector(ix[h],sg,s) for sg in signs]
        print("unbounded pilot",h,"slack",s,
              "counts across 8 closed orthants: inclusion,nonempty positive,zero inside generator ideal",
              tuple(map(sum,zip(*got))),"elapsed",round(time.monotonic()-t0,2),flush=True)
        if time.monotonic()-t0>200: raise SystemExit
```
