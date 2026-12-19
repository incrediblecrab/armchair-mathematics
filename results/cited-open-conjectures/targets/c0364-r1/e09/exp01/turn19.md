```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import ctypes as ct, ctypes.util, hashlib, time
import numpy as np

# Double-unit tie, arbitrary endpoint plateaus: exhaust every case in
# which each partition has at most three distinct parts in rows 2..7.
# Prioritize two or more closed input endpoints, then exactly one.
# Use the actual LR rule at compressed leaves; do not assume that
# projecting away a Horn inequality preserves the LR coefficient.
start=time.monotonic()

@lru_cache(maxsize=24000)
def tabs(l,m,n,cap):
    if (sum(l)+sum(m)!=sum(n) or any(x>y for x,y in zip(l,n))
        or any(min(p)<0 or any(a<b for a,b in zip(p,p[1:])) for p in (l,m,n))):
        return ()
    N=len(n); out=[]; path=[]
    def visit(i,used,prev):
        if i==N:
            out.append(tuple(path)); return
        w=n[i]-l[i]
        caps=[min(m[k]-used[k],used[k-1]-used[k] if k else w) for k in range(i+1)]
        tail=[0]*(i+2)
        for k in reversed(range(i+1)): tail[k]=tail[k+1]+caps[k]
        acc=[]
        def row(k,left):
            if k>i:
                if not left:
                    path.append(tuple(acc)+(0,)*(N-i-1))
                    visit(i+1,tuple(a+b for a,b in zip(used,path[-1])),tuple(np.cumsum(acc)))
                    path.pop()
                return
            hi=min(caps[k],left)
            if i: hi=min(hi,l[i-1]-l[i]+(prev[k-1] if k else 0)-(w-left))
            for z in range(max(0,left-tail[k+1]),hi+1):
                acc.append(z); row(k+1,left-z); acc.pop()
                if len(out)==cap: break
        if w<=tail[0]: row(0,w)
    visit(0,(0,)*N,())
    return tuple(out)

def horns(n):
    rows=[]
    for r in range(1,n):
        S=list(combinations(range(n),r))
        sh={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
        idx={s:tuple(int(i in s) for i in range(n)) for s in S}
        by={}
        for s in S: by.setdefault(sum(sh[s]),[]).append(s)
        for a,b in product(S,repeat=2):
            for c in by.get(sum(sh[a])+sum(sh[b]),()):
                if len(tabs(sh[a],sh[b],sh[c],2))==1:
                    rows.append(idx[a]+idx[b]+tuple(-i for i in idx[c]))
    return np.array(rows,dtype=np.int32)
H=horns(8); H6=horns(6); assert len(H)==8499
G=list(combinations(range(1,6),2))+[(i,) for i in range(1,6)]+[()]
def cost(s): return sum((b-a)*(b-a-1)//2 for a,b in zip((0,)+s,s+(6,)))
def icost(s,u,a):
    # The rare constant middle case already costs 15.
    return cost(s)+(0 if u else (s+(6,))[0])+(0 if a else 6-((0,)+s)[-1])+int(not s and not u and not a)
def rev(s): return tuple(6-i for i in s[::-1])
def orbit(o):
    A,B,C,g=o; u,v,a,b=g
    return {(A,B,C,g),(B,A,C,(v,u,b,a)),(rev(A),rev(B),rev(C),(a,b,u,v)),
            (rev(B),rev(A),rev(C),(b,a,v,u))}
jobs=set()
for A,B,C in product(G,repeat=3):
    for g in product((0,1),repeat=4):
        u,v,a,b=g
        if sum(g)==4: continue
        x,y,z=icost(A,u,a),icost(B,v,b),cost(C)
        if max(x,y,z)<=9 and x+y+z<=13: jobs.add(min(orbit((A,B,C,g))))
jobs=sorted(jobs,key=lambda t:(sum(t[3]),t))
print("non-all-positive endpoint masks, reps by number of positive gaps",
      sorted(Counter(sum(t[3]) for t in jobs).items()),"ordered support/flag cells",
      sum(len(orbit(t)) for t in jobs),flush=True)

# For center directions y: 5 gaps on each side, then last output part.
# Input widths <=3 are ONLY a source of rays. Check terminal boundedness
# exactly after subtracting their translates; report any unfinished cells.
@lru_cache(None)
def parts(area,w,n):
    if not n: return ((),) if not area else ()
    return tuple((v,)+u for v in range((area+n-1)//n,min(w,area)+1)
                 for u in parts(area-v,v,n-1))
def gaps(p): return tuple(a-b for a,b in zip(p,p[1:]))
ins=[p+(0,) for k in range(16) for p in parts(k,3,5) if len(set(p+(0,)))<=3]
feas=set()
for a,b in product(ins,repeat=2):
    vs=[v for v in parts(sum(a)+sum(b),a[0]+b[0],6) if len(set(v))<=3]
    if not vs: continue
    batch=np.array([a+b+v for v in vs],dtype=np.int32)
    for v,ok in zip(vs,np.all(batch@H6.T>=0,axis=1)):
        if ok: feas.add(gaps(a)+gaps(b)+gaps(v)+(v[-1],))
Z=(0,)*16
rays=[]
for y in sorted(feas-{Z},key=lambda p:(sum(p[:10]),p)):
    if not any(tuple(a-b for a,b in zip(y,r)) in feas for r in rays): rays.append(y)
def boundary(y,g,t):
    u,v,a,b=g
    def side(h,k): return tuple(k+sum(h[i:]) for i in range(6))
    L=side(y[:5],a); M=side(y[5:10],b); N=side(y[10:15],y[15]+a+b)
    return (L[0]+u,)+L+(0,),(M[0]+v,)+M+(0,),(L[0]+M[0]+u+v-t,)+N+(t,)
g0=(0,)*4
E=np.eye(16,dtype=np.int32)
Pd=np.array([boundary(e,g0,0) for e in E],dtype=np.int32).transpose(1,2,0)
for y in rays: assert tabs(*boundary(y,g0,0),1)
print("center feasible pool",len(feas),"certified directions",len(rays),flush=True)

lib=ct.CDLL(ctypes.util.find_library("isl"))
ptr=ct.c_void_p; ci=ct.c_int; cs=ct.c_char_p
def api(n,ret,*args):
    f=getattr(lib,"isl_"+n); f.restype=ret; f.argtypes=args; return f
ctx=api("ctx_alloc",ptr)()
rd=api("basic_set_read_from_str",ptr,ptr,cs); red=api("basic_set_remove_redundancies",ptr,ptr)
fromb=api("set_from_basic_set",ptr,ptr); cp=api("set_copy",ptr,ptr)
sub=api("set_subtract",ptr,ptr,ptr); coal=api("set_coalesce",ptr,ptr)
bd=api("set_is_bounded",ci,ptr); empty=api("set_is_empty",ci,ptr)
mp=api("map_read_from_str",ptr,ptr,cs); apply=api("set_apply",ptr,ptr,ptr)
free=api("set_free",ptr,ptr); cb=ct.CFUNCTYPE(ci,ptr,ptr)
each=api("set_foreach_point",ci,ptr,cb,ptr)
coord=api("point_get_coordinate_val",ptr,ptr,ci,ci)
num=api("val_get_num_si",ct.c_long,ptr); vf=api("val_free",ptr,ptr); pf=api("point_free",ptr,ptr)

@lru_cache(None)
def projected(g):
    B=np.array(boundary(Z,g,1),dtype=np.int32)
    ray=B-np.array(boundary(Z,g0,1),dtype=np.int32)
    P=np.concatenate([B[:,:,None],Pd],axis=2)
    hr=H@ray.ravel(); assert min(hr)>=0
    h=H[hr==0]@P.reshape(24,17); h[:,0]-=1
    # Positive outer gaps are compressed to one by paired columns of
    # heights 1 and 7. Dropping rows with positive slope is safe for a
    # lower bound; a genuine extremizer will also be checked uncompressed.
    delta=(P[0]+P[1]-P[2]).cumsum(0)
    w=delta[1:6].copy(); w[:,0]-=2
    raw=[h,w]
    for i in range(2):
        if not ray[i,0]:
            h=P[i,0].copy(); h[0]-=5; raw.append(h[None,:])
    top=P[2,0]-P[2,1]; bot=P[2,6]-P[2,7]
    raw.append(np.array([top,bot]))
    trace=(P[0]+P[1]-P[2]).sum(0)
    assert trace[0]==0 and trace[-1]==-6
    ar=np.vstack(raw)
    ar=np.unique(6*ar+ar[:,-1,None]*trace,axis=0)
    return ar,trace,top,bot,hr

def compact(A):
    den=np.gcd.reduce(np.abs(A[:,1:]),axis=1)
    if np.any((den==0)&(A[:,0]<0)): return None
    h=A[den>0]//den[den>0,None]
    h=h[np.lexsort((h[:,0],)+tuple(h[:,i] for i in range(h.shape[1]-1,0,-1)))]
    return h[np.r_[True,np.any(h[1:,1:]!=h[:-1,1:],axis=1)]]

def pts_for(rows,trace,rr,take):
    xs=["x%d"%i for i in take]; vs=",".join(xs)
    def expr(h):
        return str(h[0])+"".join(("+" if a>0 else "-")+str(abs(a))+"*"+s
                                for a,s in zip(h[1:],xs) if a)
    con=[expr(trace)+" = 0"]+[expr(h)+" >= 0" for h in rows]
    b=red(rd(ctx,("{ ["+vs+"] : "+" and ".join(con)+" }").encode())); assert b
    C=fromb(b)
    if empty(C): free(C); return []
    rest=cp(C)
    for r in rr:
        y=np.array(r,dtype=int)[take]; assert min(rows[:,1:]@y)>=0 and trace[1:]@y==0
        # The retained slab is the union of 0<=c_i+A_i x<A_i r over
        # A_i r>0, intersected with the previous remainder.
        target=",".join(s+"+"+str(k) if k else s for s,k in zip(xs,y))
        tr=mp(ctx,("{ ["+vs+"] -> ["+target+"] }").encode())
        rest=coal(sub(rest,apply(cp(C),tr))); assert rest
    free(C)
    if bd(rest)!=1: free(rest); return None
    pts=[]
    @cb
    def collect(pt,_):
        p=[0]*16
        for j,i in enumerate(take):
            v=coord(pt,3,j); p[i]=num(v); vf(v)
        pf(pt); pts.append(tuple(p)); return 0
    assert each(rest,collect,None)==0
    free(rest); return pts

def solve(job):
    A,B,C,g=job; u,v,a,b=g
    ar,tr,top,bot,hr=projected(g)
    take=[5*i+j-1 for i,S in enumerate((A,B,C)) for j in S]+[15]
    cols=[0]+[1+i for i in take]; drop=set(range(16))-set(take)
    rr=[r for r in rays if all(not r[i] for i in drop)]
    ip,iq=icost(A,u,a),icost(B,v,b)
    room=min(13-ip-iq,9)-cost(C)
    # A closed output endpoint costs the length of the adjacent center
    # block. If either input endpoint opens, delta_2,delta_6>=2 ensure
    # that the corresponding compressed output endpoint already opens.
    penalties=((C+(6,))[0] if not (u or v) else 0,
               6-((0,)+C)[-1] if not (a or b) else 0)
    force=tuple(i for i,k in enumerate(penalties) if k>room)
    branches=[force] if force or sum(penalties)<=room else [(0,),(1,)]
    pos=np.array([(-1,)+tuple(E[i]) for i in take[:-1]],dtype=np.int32)
    pts=set(); corehash=hashlib.sha256()
    for branch in branches:
        extra=[pos[:,cols]]
        for k in branch:
            h=(top,bot)[k].copy(); h[0]-=1
            extra.append(h[None,cols])
        rows=compact(np.vstack([ar[:,cols]]+extra))
        if rows is None: continue
        corehash.update(np.array(rows,dtype="<i4").tobytes())
        out=pts_for(rows,tr[cols],rr,take)
        if out is None: return "unbounded",0,None,None
        pts.update(out)
    if not pts: return "empty",0,None,None
    sha=hashlib.sha256(); best=None; low=0
    for y in sorted(pts):
        T=boundary(y,g,1)
        ts=tabs(*T,32)
        sha.update(repr((y,ts[:4])).encode()+b"\n")
        if best is None or len(ts)<best[0]: best=(len(ts),y,T,ts[:4])
        if len(ts)<4:
            # Positive outer endpoints can be increased together until
            # every formerly dropped Horn strictness/width bound holds.
            k=1
            while k<65536:
                U=boundary(y,tuple(k*t for t in g),1)
                if min(H@np.array(sum(U,())))>=1 and min(U[0][0],U[1][0])>=5: break
                k*=2
            assert k<65536
            ut=tabs(*U,4)
            if len(ut)<4:
                print("LOW full boundary",job,U,"all row multiplicities",ut,flush=True)
                if len(ut)==3:
                    import sympy as sp
                    for m in (2,3,4,6):
                        scaled=tuple(tuple(m*i for i in p) for p in U)
                        tt=tabs(*scaled,80); V=[sp.Matrix(np.array(x).ravel().tolist()) for x in tt]
                        piv=sp.Matrix.hstack(*(v-V[0] for v in V[1:])).rref()[1] if len(V)>1 else ()
                        print("dilation",m,"capped count",len(tt),"affine rank at least",len(piv),flush=True)
                        if len(piv)>=3:
                            print("four rational hives in LR coordinates: divide by",m,
                                  [tt[0]]+[tt[i+1] for i in piv[:3]],flush=True); break
                return "low",len(pts),best,None
            low+=1
    return ("compressed low" if low else "covered"),len(pts),best,(tuple(rr),corehash.hexdigest(),sha.hexdigest())

stats=Counter(); weighted=Counter(); leaves=Counter(); mins=Counter()
audit=hashlib.sha256(); best=None; upper=None
for i,job in enumerate(jobs):
    if time.monotonic()-start>252: break
    st,n,b,h=solve(job); mode=sum(job[-1])
    stats[mode,st]+=1; weighted[mode,st]+=len(orbit(job)); leaves[mode]+=n
    audit.update(repr((job,st,n,h)).encode()+b"\n")
    if b:
        mins[b[0]]+=1
        if best is None or b[0]<best[0]: best=(b[0],job,b[1])
        if upper is None or b[0]<upper[0]:
            k=1
            while k<65536:
                T=boundary(b[1],tuple(k*z for z in job[-1]),1)
                if min(H@np.array(sum(T,())))>=1 and min(T[0][0],T[1][0])>=5: break
                k*=2
            assert k<65536
            d=np.cumsum(np.array(T[0])+T[1]-T[2])[:-1]
            ts=tabs(*T,64)
            if max(d)>=4 and len(ts)<64 and (upper is None or len(ts)<upper[0]):
                words=tuple(tuple("".join(str(j+1)*v for j,v in enumerate(row)) for row in t) for t in ts[:4])
                upper=(len(ts),T,tuple(map(int,d)),words)
                print("actual residual upper witness",upper,flush=True)
    if i%35==0 or st not in ("empty","covered"):
        print("cell",i,job,st,n,"seconds",round(time.monotonic()-start,2),flush=True)
    if st=="low": break
print("TOTAL reps",dict(stats),"ordered",dict(weighted),"terminal leaves by positive-end count",dict(leaves),
      "minimum-per-nonempty-rep histogram capped at 32",sorted(mins.items()),
      "lower certificate",best,"attained upper",upper,"next index",sum(stats.values()),"of",len(jobs),
      "audit SHA256",audit.hexdigest(),"seconds",round(time.monotonic()-start,2),flush=True)
```
