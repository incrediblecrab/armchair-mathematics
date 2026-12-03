```python
import ctypes as C, ctypes.util, hashlib, itertools as it, json, time, zlib
from collections import Counter
from functools import lru_cache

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
ref=[tuple(E[i]-d[i]*dot(r,E) for i in range(3)) for r,d in zip(roots,cor)]
neg=[[not positive(act(next(g for g in F if act(h,g)==E),r)) for r in roots] for h in F]
def length(p,h): return sum(abs(dot(r,p)-e) for r,e in zip(roots,neg[ix[h]]))
def step(p,h,s): return add(p,act(h,B[s])),act(h,S[s])
@lru_cache(None)
def word(p,h):
    if (p,h)==(O,E): return ()
    for s in range(4):
        n=act(h,N[s]); k=int(s==0)-dot(p,n)
        if k<0 or (k==0 and not positive(n)): return word(*step(p,h,s))+(s,)
    raise AssertionError
def ideal(p,h):
    w=word(p,h); assert len(w)==length(p,h)
    st={(O,E)}
    for s in w: st |= {step(q,g,s) for q,g in st}
    return st
def family(n):
    return [((0,-2*n,0),(1,2,-3)),
            ((2-2*n,-1,-1),(-3,2,1)),((0,1-2*n,-1),(-3,2,1)),
            ((1,1-2*n,0),(3,2,-1)),((2*n-1,-1,0),(3,2,-1))]
normals=tuple(r for r in it.product((-1,0,1),repeat=3) if any(r))
ni={r:i for i,r in enumerate(normals)}
signs=tuple(it.product((-1,1),repeat=3))
tables=[]
for p,h in family(3):
    st=ideal(p,h)
    tables.append([tuple(max(dot(q,r) for q in pts)-6 for r in normals)
                   for g in F for pts in [[q for q,j in st if j==g]]])
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=json.dumps(tables,separators=(",",":")).encode()
assert sha(raw)=="d6106a724da17ec3f660b19b587cd400c3851ed4ba8edbe35f6dabf07558db83"
def simplify(c):
    return [(r,k) for r,k in zip(normals,c) if not any(
        c[ni[r[:i]+(1,)+r[i+1:]]]+c[ni[r[:i]+(-1,)+r[i+1:]]]<2*k+2
        for i in range(3) if not r[i])]
fac=[[simplify(c) for c in table] for table in tables]
assert all(len(row)==8 for row in fac[0])
assert min(map(min,tables[0]))>=-2 and min(map(min,tables[1]))>=-4
assert all(max(row)<=0 for row in tables[0])

# The hull/padding identities for exactly these tables were checked in turn 4.
# For slack s=2n-|p|_1 >=4 the entire even ball of radius R=2n-2
# belongs to every target orientation. Its three short lines have sizes
# R+1-|p|_1+|p_i|, its six long lines R+1-|p_k| (k uninvolved).
# Subtracting L=10n+1 gives q >= 4s-10 > 0. Only s=0,2 can be zero.
lib=C.CDLL(ctypes.util.find_library("isl")); vp=C.c_void_p
@lru_cache(None)
def fun(name,ret,*args):
    f=getattr(lib,"isl_"+name); f.restype=ret; f.argtypes=list(args); return f
ctx=fun("ctx_alloc",vp)()
def need(x):
    if not x: raise RuntimeError("NULL from ISL")
    return x
def parse(kind,s): return need(fun(kind+"_read_from_str",vp,vp,C.c_char_p)(ctx,s.encode()))
def op(name,*v): return need(fun(name,vp,*([vp]*len(v)))(*v))
def cp(kind,v): return op(kind+"_copy",v)
def free(kind,v): fun(kind+"_free",vp,vp)(v)
def flag(name,*v):
    n=fun(name,C.c_int,*([vp]*len(v)))(*v)
    if n not in (0,1): raise RuntimeError(name)
    return bool(n)
def sets(s): return parse("set","[n] -> { [x,y,z] : "+s+" }")
def empty(): return sets("false")
def is_empty(a): return flag("set_is_empty",a)
def coal(a): return op("set_coalesce",a)
def un(a,b): return coal(op("set_union",a,b))
def inter(a,b): return op("set_intersect",a,b)
def sub(a,b): return op("set_subtract",a,b)
def keep(a): return cp("set",a)
def text(kind,a):
    ptr=need(fun(kind+"_to_str",vp,vp)(a))
    out=C.string_at(ptr).decode()
    libc.free(ptr)
    return out
libc=C.CDLL(None); libc.free.restype=None; libc.free.argtypes=[vp]
def sample(a):
    pt=op("set_sample_point",keep(a)); s=text("point",pt); free("point",pt); return s
def lin(r,names=("x","y","z")):
    return "("+"".join(("+" if k>0 else "-")+str(abs(k))+"*"+v for k,v in zip(r,names) if k).lstrip("+")+")" if any(r) else "0"
def body(row,d=O):
    return " and ".join(f"{lin(r+(dot(r,d),),('x','y','z','u'))} <= 2*n+({k})" for r,k in row)
lattice="n>=3 and (x+y+z) mod 2=0"
def shape(j,i): return sets(lattice+" and "+body(fac[j][i]))
def orth(sg):
    return " and ".join(v+(">=0" if t>0 else "<0") for v,t in zip("xyz",sg))
def getzero(i):
    Z=empty(); stats=Counter()
    for sg,s in it.product(signs,(0,2)):
        dom=f"n>=3 and {orth(sg)} and {lin(sg)}=2*n-{s} and "+body(fac[0][i])
        dm=sets(dom)
        if is_empty(dm):
            free("set",dm); continue
        cost=parse("pw_aff","[n] -> { [x,y,z] -> [(-10*n-1)] : "+dom+" }")
        for r,(f,d) in enumerate(zip(ref,cor)):
            j=ix[act(f,F[i])]
            mm=parse("map","[n] -> { [x,y,z] -> [u] : "+dom+" and "+body(fac[0][j],d)+" }")
            if flag("map_is_empty",mm):
                free("map",mm); continue
            mn=need(fun("map_dim_min",vp,vp,C.c_int)(cp("map",mm),0))
            mx=need(fun("map_dim_max",vp,vp,C.c_int)(mm,0))
            one=need(fun("val_int_from_si",vp,vp,C.c_long)(ctx,1))
            cnt=op("pw_aff_add_constant_val",op("pw_aff_sub",mx,mn),one)
            cost=op("pw_aff_coalesce",op("pw_aff_union_add",cost,cnt))
        nonneg=op("pw_aff_nonneg_set",cp("pw_aff",cost))
        assert flag("set_is_equal",nonneg,dm)
        free("set",nonneg); free("set",dm)
        z=op("pw_aff_zero_set",cost)
        stats["sectors"]+=1
        if not is_empty(z): stats["zero_slack"+str(s)]+=1
        Z=un(Z,z)
    return Z,stats

start=time.monotonic(); zs=[]; ps=[]; ins=[]; sector_stats=Counter()
for i,h in enumerate(F):
    z,ct=getzero(i); sector_stats.update(ct)
    m=shape(0,i); g=empty()
    for j in range(1,5): g=un(g,shape(j,i))
    assert flag("set_is_subset",g,m),("generator ideal leaks",h)
    p=coal(sub(m,keep(z)))
    if not flag("set_is_subset",p,g):
        diff=sub(keep(p),keep(g))
        print("positive outside proposed ideals",h,sample(diff),flush=True); raise SystemExit
    zs.append(z); ps.append(p); ins.append(coal(inter(keep(z),g)))
    if (i+1)%12==0: print("classified",i+1,"orientations",round(time.monotonic()-start,1),flush=True)

# The set G below the four generators is now proved downward closed and
# contains all positives. Verify a positive upward detector for EVERY x in Z∩G.
# For alpha positive, k=<alpha,p>+u. The alcoves A and xA must lie
# on the same side of <alpha,X>=k. When u=0 use sign(h^{-1} alpha).
def relation(i,r,mode):
    d=cor[r]; t=lin(roots[r]); k=f"({t}+u)"
    high="u>=0" if neg[i][r] else "u>=1"
    low="u<=-1" if neg[i][r] else "u<=0"
    up=f"(({k}>=1 and {high}) or ({k}<=0 and {low}))"
    opts={"small_u":"-1<=u<=1","small_k":f"0<={k}<=1","any":"true"}
    eq=" and ".join(f"{o}={v}+({c}*u)" for v,o,c in zip("xyz","abc",d))
    return parse("map",f"[n] -> {{ [x,y,z] -> [a,b,c] : exists (u : {eq} and {up} and {opts[mode]}) }}")

for i,h in enumerate(F):
    # Independent check of the side-of-wall formula against lengths on
    # both sides of k=0 and on u=0, for short as well as long roots.
    for r,(rr,dd) in enumerate(zip(roots,cor)):
        for p in [(0,0,0),(-2,3,1),(2,-3,-1),(1,1,0)]:
            for u in (-3,-1,0,1,3):
                k=dot(rr,p)+u
                predicted=(k>=1 and (u>0 or (not u and neg[i][r]))) or (k<=0 and (u<0 or (not u and not neg[i][r])))
                a=add(p,tuple(u*c for c in dd))
                assert predicted==(length(a,act(ref[r],h))>length(p,h))

tot=Counter(); digest=hashlib.sha256(); certbytes=bytearray()
for i,h in enumerate(F):
    todo=keep(ins[i])
    row=[h,text("set",zs[i]),[]]
    if not is_empty(todo): tot["orientations_with_zeros_in_G"]+=1
    for mode in ("small_u","small_k","any"):
        if not is_empty(todo): tot["orientations_trying_"+mode]+=1
        for r in range(9):
            if is_empty(todo): break
            j=ix[act(ref[r],h)]
            mm=op("map_intersect_domain",relation(i,r,mode),keep(todo))
            mm=op("map_intersect_range",mm,keep(ps[j]))
            detected=coal(op("map_domain",mm))
            if not is_empty(detected):
                tot["nonempty_pieces_"+mode]+=1
                row[2].append((mode,r,text("set",detected)))
            todo=coal(sub(todo,detected))
    if not is_empty(todo):
        print("NO DETECTOR at",h,sample(todo),"remaining formula",text("set",todo),flush=True)
        raise SystemExit
    free("set",todo)
    s=(json.dumps(row,separators=(",",":"))+"\n").encode()
    digest.update(s); certbytes+=s
    if (i+1)%12==0: print("detector certificates",i+1,round(time.monotonic()-start,1),flush=True)
print("UNBOUNDED UNSAT n>=3",dict(sector_stats),dict(tot),"certificate bytes",len(certbytes),
      "zlib bytes",len(zlib.compress(certbytes,9)),"sha256",digest.hexdigest(),flush=True)
for h in (E,(1,2,-3)):
    i=ix[h]
    print("sample zero formula",h,text("set",zs[i]))
```
