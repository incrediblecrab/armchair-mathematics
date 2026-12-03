```python
import ctypes as C, ctypes.util, hashlib, itertools as it, json, time, zlib
from collections import Counter
from functools import lru_cache
import numpy as np

E=(1,2,3); O=(0,0,0)
S=((-2,-1,3),(2,1,3),(1,3,2),(1,2,-3))
B=((1,1,0),O,O,O); N=((-1,-1,0),(1,-1,0),(0,1,-1),(0,0,1))
def act(h,v): return tuple(v[k-1] if k>0 else -v[-k-1] for k in h)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sc(k,v): return tuple(k*x for x in v)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def positive(r): return next(x for x in r if x)>0
F=sorted(tuple(a*b for a,b in zip(p,s)) for p in it.permutations(E) for s in it.product((-1,1),repeat=3))
ix={h:i for i,h in enumerate(F)}
inv={h:next(g for g in F if act(h,g)==E) for h in F}
roots=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]
cor=[sc(2 if dot(r,r)==1 else 1,r) for r in roots]
ref=[tuple(E[i]-d[i]*dot(r,E) for i in range(3)) for r,d in zip(roots,cor)]
neg={h:[not positive(act(inv[h],r)) for r in roots] for h in F}
def length(p,h): return sum(abs(dot(r,p)-e) for r,e in zip(roots,neg[h]))
def step(p,h,s): return add(p,act(h,B[s])),act(h,S[s])
@lru_cache(None)
def word(p,h):
    if (p,h)==(O,E): return ()
    for s in range(4):
        n=act(h,N[s]); k=int(s==0)-dot(p,n)
        if k<0 or (k==0 and not positive(n)): return word(*step(p,h,s))+(s,)
    raise AssertionError
V=tuple(sc(v,tuple(int(i==j) for i in range(3))) for j in range(3) for v in (-2,2))
norm=tuple(r for r in it.product((-1,0,1),repeat=3) if any(r))
ni={r:i for i,r in enumerate(norm)}
signs=list(it.product((-1,1),repeat=3))
cap=10; side=2*cap+3; stride=(side**2,side,1)
P=np.array([p for p in it.product(range(-cap,cap+1),repeat=3) if sum(p)%2==0 and sum(map(abs,p))<=cap],dtype=np.int16)
addr=(P.astype(np.int32)+cap+1)@np.array(stride)
values=P@np.array(norm,dtype=np.int16).T
nb=(side**3+7)//8
def pack(m):
    a=np.zeros(side**3,dtype=np.uint8); a[addr]=m
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def unpack(b):
    return np.unpackbits(np.frombuffer(b.to_bytes(nb,"little"),dtype=np.uint8),bitorder="little")[addr].astype(bool)
inner=pack(True); initial=pack(np.all(P==0,axis=1))
steps=[[(ix[act(h,S[s])],dot(act(h,B[s]),stride)) for h in F] for s in range(4)]
def shift(b,k): return b<<k if k>=0 else b>>-k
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
def padded(b):
    a=0
    for v in V: a|=shift(b,dot(v,stride))
    return a
@lru_cache(None)
def hull(b,m):
    if not b: return None
    h=values[unpack(b)].max(axis=0)
    assert max(h[ni[s]] for s in signs)<=2*m
    if pack(np.all(values<=h,axis=1))!=b: return None
    return tuple(int(k)-2*m for k in h)
@lru_cache(None)
def facets(c):
    return tuple((r,k) for r,k in zip(norm,c) if not any(
        c[ni[r[:i]+(1,)+r[i+1:]]]+c[ni[r[:i]+(-1,)+r[i+1:]]]<2*k+2
        for i in range(3) if not r[i]))
def lin(r):
    return "("+"".join(("+" if k>0 else "-")+str(abs(k))+"*"+v for k,v in zip(r,"xyz") if k).lstrip("+")+")"
lib=C.CDLL(ctypes.util.find_library("isl")); vp=C.c_void_p
@lru_cache(None)
def fn(n,ret,*args):
    f=getattr(lib,"isl_"+n); f.restype=ret; f.argtypes=list(args); return f
ctx=fn("ctx_alloc",vp)()
def shape(c,v,m):
    s="{ [n,x,y,z] : n >= %d and (x+y+z) mod 2=0 and "%m+" and ".join(
        f"{lin(r)} <= 2*n+({k+dot(r,v)})" for r,k in facets(c))+" }"
    a=fn("set_read_from_str",vp,vp,C.c_char_p)(ctx,s.encode()); assert a
    return a
sym=[[ni[act(f,r)] for r in norm] for f in F]
@lru_cache(None)
def orbit(c): return min(tuple(c[j] for j in perm) for perm in sym)
@lru_cache(None)
def induction(c,m):
    a=shape(tuple(x+2 for x in c),O,m); u=None
    for v in V:
        b=shape(c,v,m)
        u=b if u is None else fn("set_union",vp,vp,vp)(u,b)
        assert u
    t=fn("set_is_equal",C.c_int,vp,vp)(a,u)
    for z in [a,u]: fn("set_free",vp,vp)(z)
    assert t in (0,1)
    return bool(t)

t0=time.monotonic(); stats=Counter(); fails=[]; cert=[]; shapes={}; signatures=set(); widths=Counter()
fref=[[ix[act(r,h)] for r in ref] for h in F]
def sid(c):
    if c not in shapes: shapes[c]=len(shapes)
    return shapes[c]
for v,h in it.product(V,F):
    proof=None
    for m in (2,3,4):
        p=sc(m,v); a=ideal(p,h); b=ideal(add(p,v),h)
        if [padded(z) for z in a]!=b: continue
        table=[hull(z,m) for z in a]
        if None in table: continue
        if not all(induction(orbit(c),m) for c in set(table)): continue
        # A single fixed right block for every subsequent step.
        block=act(inv[h],v)
        assert act(h,block)==v and length(block,E)==10
        assert all((dot(r,p)-e)*dot(r,v)>=0 for r,e in zip(roots,neg[h]))
        proof=(m,table); break
    if proof is None:
        fails.append((v,h)); continue
    m,table=proof
    ids=[sid(c) for c in table]
    const=length(sc(m,v),h)-10*m
    C0=2*((-min(map(min,table))+1)//2)
    boundary=tuple(s for s in range(0,max(C0,(9*C0-9+const)//4+1),2))
    stats[m]+=1; widths[(C0,len(boundary))]+=1
    cert.append([v,h,m,const,ids])
    for i,c in enumerate(table):
        signatures.add((const,ids[i],tuple(ids[j] for j in fref[i])))
raw=json.dumps([list(shapes),cert],separators=(",",":")).encode()
print("all axial reduced-word families: successes by induction base",dict(stats),"failed",len(fails),fails[:4])
print("unbounded hull certificates: #direction tables, #ISL orbit/base inductions, SHA256, compressed bytes",
      len(shapes),induction.cache_info().currsize,hashlib.sha256(raw).hexdigest(),len(zlib.compress(raw,9)))
print("inner even ball offset / #boundary slack values / family count",dict(sorted(widths.items())))
print("distinct labeled fiber geometry signatures",len(signatures),"elapsed",round(time.monotonic()-t0,2),flush=True)

# For the hard ray, compute independently reproducible near-misses using
# explicit mirrors. Look for an affine base sequence whose positive neighbors
# all have rise >=3, rather than just an empirical aggregate rise histogram.
def analysis(n):
    v=(0,-2,0); h=(1,2,-3); w=word(sc(n,v),h); rows=ideal(sc(n,v),h); L=len(w)
    mask=np.stack([unpack(b) for b in rows]); deg=np.zeros(mask.shape,dtype=np.int16)
    lens=np.stack([np.abs(P@np.array(roots,dtype=np.int16).T-np.array(neg[g],dtype=np.int16)).sum(axis=1) for g in F])
    fibers=[]
    for rr,dd,tt in zip(roots,cor,ref):
        d=np.array(dd); i=next(i for i,x in enumerate(dd) if x); u=P[:,i]//d[i]
        _,fid=np.unique(P-u[:,None]*d,axis=0,return_inverse=True)
        fid=fid.ravel(); o=np.argsort(fid); first=np.r_[0,np.flatnonzero(np.diff(fid[o]))+1]
        perm=np.array([ix[act(tt,g)] for g in F])
        cnt=np.add.reduceat(mask[:,o],first,axis=1,dtype=np.int16)
        deg+=cnt[perm[:,None],fid]
        fibers.append((perm,fid,u))
    hard={}; rise=Counter(); num=[int(mask.sum()),int((mask&(deg>L)).sum())]
    for i,j in zip(*np.nonzero(mask&(deg==L))):
        good=[]; covers=[]
        for r,(perm,fi,u) in enumerate(fibers):
            t=perm[i]; js=np.flatnonzero((fi==fi[j]) & mask[t] & (lens[t]>lens[i,j]))
            for k in js:
                y=(r,int(dot(roots[r],P[j])+u[k]-u[j]),tuple(map(int,P[k])),F[t],int(deg[t,k]),int(lens[t,k]-lens[i,j]))
                if y[-1]==1: covers.append(y)
                if deg[t,k]>L: good.append(y)
        least=min((y[-1] for y in good),default=0); rise[least]+=1
        if least>=3: hard[tuple(map(int,P[j])),F[i]]=(covers,good)
    return num,rise,hard
sets=[]
for n in (2,3,4,5):
    num,hist,hard=analysis(n)
    print("axial hard ray n,size,positive,zero by least rise (0=no detector)",n,num,dict(hist),flush=True)
    sets.append(hard)
candidates=[]
for p,h in sets[0]:
    for v in V:
        ray=[(add(p,sc(i,v)),h) for i in range(4)]
        if all(z in a for z,a in zip(ray,sets)):
            cv,go=sets[-1][ray[-1]]
            candidates.append((len(go),len(cv),p,h,v))
if candidates:
    _,_,p,h,v=min(candidates)
    print("affine rise-three base pattern: at n=2 then increments",p,h,v)
    for i,a in enumerate(sets):
        cv,go=a[add(p,sc(i,v)),h]
        print("n",i+2,"covers (root id,mirror index,degree)",[(y[0],y[1],y[4]) for y in cv],
              "positive upward (root id,mirror index,degree,rise)",[(y[0],y[1],y[4],y[5]) for y in go])
```

