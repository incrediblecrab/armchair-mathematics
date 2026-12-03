```python
import base64, ctypes as C, ctypes.util, hashlib, itertools as it, json, time, zlib
from collections import Counter
from functools import lru_cache
import numpy as np

start=time.monotonic()
E=(1,2,3); O=(0,0,0)
S=((-2,-1,3),(2,1,3),(1,3,2),(1,2,-3))
B=((1,1,0),O,O,O); N=((-1,-1,0),(1,-1,0),(0,1,-1),(0,0,1))
def act(h,v): return tuple(v[k-1] if k>0 else -v[-k-1] for k in h)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sc(k,v): return tuple(k*x for x in v)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def pos(r): return next(x for x in r if x)>0
F=sorted(tuple(a*b for a,b in zip(p,s)) for p in it.permutations(E) for s in it.product((-1,1),repeat=3))
ix={h:i for i,h in enumerate(F)}; inv={h:next(g for g in F if act(h,g)==E) for h in F}
roots=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]
cor=[sc(2 if dot(r,r)==1 else 1,r) for r in roots]
ref=[tuple(E[i]-d[i]*dot(r,E) for i in range(3)) for r,d in zip(roots,cor)]
neg={h:[not pos(act(inv[h],r)) for r in roots] for h in F}
def length(p,h): return sum(abs(dot(r,p)-e) for r,e in zip(roots,neg[h]))
def step(p,h,s): return add(p,act(h,B[s])),act(h,S[s])
@lru_cache(None)
def word(p,h):
    if (p,h)==(O,E): return ()
    for s in range(4):
        r=act(h,N[s]); k=int(s==0)-dot(p,r)
        if k<0 or (not k and not pos(r)): return word(*step(p,h,s))+(s,)
    raise AssertionError
V=tuple(tuple(s*int(i==j) for i in range(3)) for j in range(3) for s in (-2,2))
norm=tuple(r for r in it.product((-1,0,1),repeat=3) if any(r))
ni={r:i for i,r in enumerate(norm)}
signs=tuple(it.product((-1,1),repeat=3))
points=[p for p in it.product(range(-10,11),repeat=3) if sum(p)%2==0 and sum(map(abs,p))<=10]
P=np.array(points,dtype=np.int16); pj={p:j for j,p in enumerate(points)}
values=P@np.array(norm,dtype=np.int16).T
stride=(529,23,1); addr=(P.astype(np.int32)+11)@np.array(stride)
def pack(m):
    a=np.zeros(23**3,dtype=np.uint8); a[addr]=m
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def unpack(b):
    return np.unpackbits(np.frombuffer(b.to_bytes((23**3+7)//8,"little"),dtype=np.uint8),bitorder="little")[addr].astype(bool)
inner=pack(True); initial=1<<int(addr[pj[O]])
def shift(b,k): return b<<k if k>=0 else b>>-k
steps=[[(ix[act(h,S[s])],dot(act(h,B[s]),stride)) for h in F] for s in range(4)]
def ideal(p,h):
    w=word(p,h); assert len(w)==length(p,h)
    rows=[0]*48; rows[ix[E]]=initial
    for s in w:
        nxt=rows[:]
        for b,(i,k) in zip(rows,steps[s]): nxt[i] |= shift(b,k)
        rows=nxt
    assert all(not b&~inner for b in rows)
    return rows
@lru_cache(None)
def pad(b):
    a=0
    for v in V: a|=shift(b,dot(v,stride))
    return a
@lru_cache(None)
def offsets(b):
    h=values[unpack(b)].max(axis=0)
    assert max(h[ni[s]] for s in signs)<=6 and pack(np.all(values<=h,axis=1))==b
    return tuple(int(k)-6 for k in h)
@lru_cache(None)
def facets(c):
    return tuple((r,k) for r,k in zip(norm,c) if not any(
        c[ni[r[:i]+(1,)+r[i+1:]]]+c[ni[r[:i]+(-1,)+r[i+1:]]]<2*k+2
        for i in range(3) if not r[i]))
def lin(r,names=("x","y","z")):
    return "("+"".join(("+" if k>0 else "-")+str(abs(k))+"*"+v for k,v in zip(r,names) if k).lstrip("+")+")" if any(r) else "0"

lib=C.CDLL(ctypes.util.find_library("isl")); vp=C.c_void_p
@lru_cache(None)
def fn(n,ret,*args):
    f=getattr(lib,"isl_"+n); f.restype=ret; f.argtypes=list(args); return f
ctx=fn("ctx_alloc",vp)()
def need(x):
    if not x: raise RuntimeError("NULL from ISL")
    return x
def parse(kind,s): return need(fn(kind+"_read_from_str",vp,vp,C.c_char_p)(ctx,s.encode()))
def op(name,*v): return need(fn(name,vp,*([vp]*len(v)))(*v))
def cp(kind,v): return op(kind+"_copy",v)
def free(kind,v): fn(kind+"_free",vp,vp)(v)
def flag(name,*v):
    b=fn(name,C.c_int,*([vp]*len(v)))(*v); assert b in (0,1); return bool(b)
def sets(s): return parse("set","[n] -> { [x,y,z] : "+s+" }")
def keep(a): return cp("set",a)
def coal(a): return op("set_coalesce",a)
def un(a,b): return coal(op("set_union",a,b))
def sub(a,b): return coal(op("set_subtract",a,b))
def inter(a,b): return op("set_intersect",a,b)
def empty(a): return flag("set_is_empty",a)
libc=C.CDLL(None); libc.free.restype=None; libc.free.argtypes=[vp]
def text(kind,a):
    ptr=need(fn(kind+"_to_str",vp,vp)(a)); s=C.string_at(ptr).decode(); libc.free(ptr); return s
lat="n>=3 and (x+y+z) mod 2=0"
@lru_cache(None)
def body(c,d=O):
    return " and ".join(f"{lin(r+(dot(r,d),),('x','y','z','u'))} <= 2*n+({k})" for r,k in facets(c))
sym=[[ni[act(f,r)] for r in norm] for f in F]
@lru_cache(None)
def orb(c): return min(tuple(c[j] for j in perm) for perm in sym)
@lru_cache(None)
def induction(c):
    target=sets(lat+" and "+body(tuple(k+2 for k in c)))
    z=sets("false")
    for v in V:
        cond=" and ".join(f"{lin(r)}<=2*n+({k+dot(r,v)})" for r,k in facets(c))
        z=un(z,sets(lat+" and "+cond))
    assert flag("set_is_equal",target,z)
    free("set",target); free("set",z)
    return True
def table(v,h):
    p=sc(3,v); a=ideal(p,h); b=ideal(sc(4,v),h)
    assert [pad(z) for z in a]==b
    assert length(act(inv[h],v),E)==10
    assert all((dot(r,p)-e)*dot(r,v)>=0 for r,e in zip(roots,neg[h]))
    T=[offsets(b) for b in a]
    assert all(induction(orb(c)) for c in set(T))
    return T

# First extract an affine, all-power cover-only false alarm on the hard ray.
# Intercepts below use t=n-3. All slopes of floor/ceiling bounds are integral.
v0=(0,-2,0); h0=(1,2,-3); T0=table(v0,h0)
@lru_cache(None)
def line_bounds(p,v,h,r):
    lo=[]; hi=[]; test=[]; d=cor[r]
    for g,c in facets(T0[ix[act(ref[r],h)]]):
        a=dot(g,d); b=6+c-dot(g,p); m=2-dot(g,v)
        if not a: test.append((b,m))
        else:
            assert m%a==0
            if a>0: hi.append((b//a,m//a))
            else: lo.append((-((-b)//a),m//a))
    assert lo and hi
    return lo,hi,test
def bounds(p,v,h,r,t):
    lo,hi,test=line_bounds(p,v,h,r)
    if any(b+m*t<0 for b,m in test): return (1,0)
    return max(b+m*t for b,m in lo),min(b+m*t for b,m in hi)
def deg(p,v,h,t):
    return sum(max(0,b-a+1) for a,b in (bounds(p,v,h,r,t) for r in range(9)))
def up3(p,h):
    out=[]
    for r,d in enumerate(cor):
        a,b=bounds(p,O,h,r,0); j=act(ref[r],h)
        for u in range(a,b+1):
            q=add(p,sc(u,d)); rise=length(q,j)-length(p,h)
            if rise>0: out.append((r,u,q,j,rise,deg(q,O,j,0)))
    return out
def inall(p,v,h):
    return all(dot(r,p)<=6+c and dot(r,v)<=2 for r,c in facets(T0[ix[h]]))
def affine_degree(p,v,h):
    # All order changes amongst bounds (including lo vs hi+1), and all
    # feasibility changes, occur before M: unequal integer slopes differ by >=1.
    M=3
    for r in range(9):
        lo,hi,ch=line_bounds(p,v,h,r)
        cs=[0]+[k for k,m in lo+hi+ch]
        M=max(M,3+max(cs)-min(cs))
    samples=[deg(p,v,h,t) for t in range(M+2)]
    a=samples[0]; b=samples[1]-a
    return (a,b) if all(y==a+b*t for t,y in enumerate(samples)) else None
def affine_length(p,v,h):
    if any((dot(r,p)-e)*dot(r,v)<0 for r,e in zip(roots,neg[h])): return None
    return length(p,h),sum(abs(dot(r,v)) for r in roots)
def find_pattern():
    seeds=[]
    for i,b in enumerate(ideal(sc(3,v0),h0)):
        h=F[i]
        for j in np.flatnonzero(unpack(b)):
            p=points[j]
            if deg(p,O,h,0)!=31: continue
            ups=up3(p,h); good=[a for a in ups if a[-1]>31]
            if good and min(a[-2] for a in good)==3: seeds.append((len(ups),len(good),p,h,ups))
    for _,_,p,h,ups in sorted(seeds):
        for v in V:
            if not inall(p,v,h) or affine_length(p,v,h)!=(length(p,h),10): continue
            if affine_degree(p,v,h)!=(31,10): continue
            records=[]
            for r,u,q,j,rise,di in ups:
                choices=[]
                for b in range(-4,5):
                    s=add(v,sc(b,cor[r]))
                    if s not in V or not inall(q,s,j): continue
                    if affine_length(q,s,j)!=(length(q,j),10): continue
                    if affine_degree(q,s,j)!=(di,10): continue
                    choices.append((b,s))
                if not choices: break
                records.append((r,u,q,j,rise,di,choices))
            if len(records)!=len(ups): continue
            for selection in it.product(*(z[-1] for z in records)):
                # Distinct mirrors at all t>=0, not just at seed power.
                if any(a[0]==b[0] and (a[1]-b[1])*(s[0]-t[0])<0
                       for (a,s),(b,t) in it.combinations(zip(records,selection),2)): continue
                assert len(records)==31-length(p,h)
                print("ALL-POWER NEAR-MISS n=3+t: x intercept,increment,finite part,ell intercept",p,v,h,length(p,h))
                print("ALL upward neighbors (root,k intercept,k slope,rise,q), top degree=31+10t",
                      [(r,dot(roots[r],p)+u,dot(roots[r],v)+b,rise,di-31)
                       for (r,u,q,j,rise,di,_),(b,s) in zip(records,selection)],flush=True)
                return
    print("no fully affine near-miss certificate found",flush=True)
find_pattern()
line_bounds.cache_clear()

# Direct unbounded check, with no guesses about positive maximal generators.
# Certificate U is an inductive invariant: U consists of zeros and has no edge
# up to its complement. Every zero not in U has an upward edge to a positive.
@lru_cache(None)
def relation(negative,r):
    k=f"({lin(roots[r])}+u)"
    high="u>=0" if negative else "u>=1"
    low="u<=-1" if negative else "u<=0"
    eq=" and ".join(f"{o}={v}+({c}*u)" for v,o,c in zip("xyz","abc",cor[r]))
    return parse("map",f"[n] -> {{ [x,y,z] -> [a,b,c] : exists (u : {eq} and (({k}>=1 and {high}) or ({k}<=0 and {low}))) }}")
def pre(dom,rng,h,r):
    mm=op("map_intersect_domain",cp("map",relation(neg[h][r],r)),keep(dom))
    return coal(op("map_domain",op("map_intersect_range",mm,keep(rng))))
def zeroclass(T,i,L,slacks):
    z=sets("false")
    for sg,s in it.product(signs,slacks):
        ort=" and ".join(a+(">=0" if b>0 else "<0") for a,b in zip("xyz",sg))
        dom=f"n>=3 and {ort} and {lin(sg)}=2*n-{s} and "+body(T[i])
        dm=sets(dom)
        if empty(dm): free("set",dm); continue
        cost=parse("pw_aff",f"[n] -> {{ [x,y,z] -> [(-10*n-({L}))] : {dom} }}")
        for r,d in enumerate(cor):
            j=ix[act(ref[r],F[i])]
            mm=parse("map","[n] -> { [x,y,z] -> [u] : "+dom+" and "+body(T[j],d)+" }")
            if flag("map_is_empty",mm): free("map",mm); continue
            mn=need(fn("map_dim_min",vp,vp,C.c_int)(cp("map",mm),0))
            mx=need(fn("map_dim_max",vp,vp,C.c_int)(mm,0))
            one=need(fn("val_int_from_si",vp,vp,C.c_long)(ctx,1))
            cnt=op("pw_aff_add_constant_val",op("pw_aff_sub",mx,mn),one)
            cost=op("pw_aff_coalesce",op("pw_aff_union_add",cost,cnt))
        nn=op("pw_aff_nonneg_set",cp("pw_aff",cost))
        assert flag("set_is_equal",nn,dm)
        free("set",nn); free("set",dm)
        z=un(z,op("pw_aff_zero_set",cost))
    return z

def inverse_family(v,h): return sc(-1,act(inv[h],v)),inv[h]
def archive(cert):
    raw=json.dumps(cert,separators=(",",":")).encode()
    return base64.b85encode(zlib.compress(raw,9)).decode(),hashlib.sha256(raw).hexdigest()

def verify(v,h):
    T=table(v,h); L=length(sc(3,v),h)-30
    c0=2*((max(0,-min(map(min,T)))+1)//2)
    assert c0<=6
    slacks=tuple(range(0,max(c0,(9*c0-9+L)//4+1),2))
    Z=[]; Pplus=[]; U=[]; D=[]
    cache={}
    for i,g in enumerate(F):
        key=(T[i],tuple(T[ix[act(r,g)]] for r in ref))
        if key not in cache: cache[key]=zeroclass(T,i,L,slacks)
        z=keep(cache[key]); Z.append(z)
        Pplus.append(sub(sets(lat+" and "+body(T[i])),keep(z)))
    for z in cache.values(): free("set",z)
    for i,g in enumerate(F):
        a=keep(Z[i])
        for r,f in enumerate(ref):
            if empty(a): break
            b=pre(a,Pplus[ix[act(f,g)]],g,r)
            a=sub(a,b)
        assert flag("set_is_subset",a,Z[i])
        U.append(a); D.append(sub(keep(Z[i]),keep(a)))
    for i,g in enumerate(F):
        if empty(U[i]): continue
        for r,f in enumerate(ref):
            j=ix[act(f,g)]
            if empty(D[j]): continue
            b=pre(U[i],D[j],g,r)
            if not empty(b):
                pt=op("set_sample_point",keep(b))
                print("SAT: unbounded U -> D. Exact source orientation, root, point:",v,h,g,roots[r],text("point",pt),flush=True)
                print("REPLAY REQUIRED before counting this as a model.",flush=True)
                raise SystemExit
            free("set",b)
    # No U->P by construction; U->D emptiness proves closure under covers.
    # Retain exact ISL sets U, deduplicated across orientations. The input
    # table is uniquely determined from the n=3 reduced word and 26 normals.
    forms=[]; row=[]
    for a in U:
        st=text("set",a)
        if st not in forms: forms.append(st)
        row.append(forms.index(st))
    ct=(len(cache),sum(not empty(z) for z in D),len(forms))
    for a in Z+Pplus+U+D: free("set",a)
    return [v,h,forms,row],ct

covered=set(); cert=[]
# Include the sign-flip hard ray first. Work through every simple finite
# suffix and the identity on the six axial directions, modulo inversion.
order=[(v0,h0)]+[(v,h) for h in (E,S[3],S[1],S[2]) for v in V]
for v,h in order:
    if (v,h) in covered: continue
    if time.monotonic()-start>215: break
    c,ct=verify(v,h); cert.append(c)
    covered.update(((v,h),inverse_family(v,h)))
    print("UNSAT",v,h,"n>=3; distinct degree computations, orientations with detectors, invariant forms",
          ct,"elapsed",round(time.monotonic()-start,1),flush=True)
    if len(cert)==1:
        data,sha=archive(cert)
        print("hard-ray U certificate (zlib/base85)",sha,data,flush=True)
print("certified representatives",len(cert),"including inverses",len(covered),flush=True)
data,sha=archive(cert)
print("combined U certificate: raw SHA256, encoded length",sha,len(data),flush=True)
if len(data)<=12000: print("combined U certificate (zlib/base85)",data)
```
