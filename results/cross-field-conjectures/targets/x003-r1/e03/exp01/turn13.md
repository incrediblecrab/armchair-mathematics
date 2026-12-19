```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt, lcm
import base64, hashlib, struct, time, zlib
import numpy as np

# Repair the failed shape-corner calculation and target root (1967,17).
# For this run use direct tensor Bernstein bounds, not an angular-speed
# estimate. All stored bounds and all leaf decisions use integers.
W, S = 576*256, 16384
L = [v for v in product((-1,0,1), repeat=3) if v>(0,0,0)]
L += [tuple(-x for x in v) for v in L]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def ceildiv(x,y): return -((-x)//y)

rules=set()
for i in range(13):
    ms=[j for j in range(26) if dot(L[i],L[j])==1]
    for m in combinations(ms,3):
        if dot(L[m[0]],cross(L[m[1]],L[m[2]])):
            rules.update([((i,),m),(m,(i,))])
for p in combinations(range(26),2):
    if p>tuple(sorted((i+13)%26 for i in p)): continue
    ms=[j for j in range(26) if all(dot(L[i],L[j])==1 for i in p)]
    rules.update((p,m) for m in combinations(ms,2))
rules=sorted(rules)
def conditions(P,M):
    assert all(dot(L[i],L[j])==1 for i in P for j in M)
    if len(P)==len(M)==2:
        for side,grp in enumerate((P,M)):
            u,v=(L[k] for k in grp)
            yield side,u,sub(u,v)
            yield side,v,sub(v,u)
    else:
        side=int(len(M)==1)
        n=L[(P,M)[side][0]]
        v=[L[k] for k in (M,P)[side]]
        d=dot(v[0],cross(v[1],v[2]))
        assert d
        for i in range(3):
            c=cross(v[i-2],v[i-1])
            yield side,n,tuple(t if d>0 else -t for t in c)

rows=[list(conditions(*r)) for r in rules]
tests=sorted({t for row in rows for t in row})
vs=L[:13]+sorted({v for _,a,b in tests for v in (a,b)}-set(L[:13]))
V=np.array(vs,dtype=np.int64).T
ix=np.array([[tests.index(t) for t in row]+[len(tests)]*(4-len(row)) for row in rows])
gi=[np.array([(j,vs.index(a),vs.index(b)) for j,(s,a,b) in enumerate(tests) if s==side]).T for side in range(2)]
def ids(side,g):
    vals=[26*side+i for i in g] if len(g)>1 else []
    return vals+[52]*(3-len(vals))
RIDS=np.array([ids(0,p)+ids(1,m) for p,m in rules]).T
DIR=np.array([(1,i,j) for i,j in product((-1,1),repeat=2)]+[(1,0,0),(0,1,0),(0,0,1)],dtype=np.int64)
BITS=np.array([170,204,240],dtype=np.uint8)
CH=list(product((0,1),repeat=3))
GRID=np.array(list(product(range(3),repeat=3)),dtype=np.int64).T

def contract(raw):
    a,b,c,r,s=map(list,raw)
    for _ in range(4):
        r[0]=max(r[0],isqrt(max(0,W**2-a[1]**2)))
        a[0]=max(a[0],isqrt(max(0,W**2-r[1]**2)))
        den=W**2-c[1]**2
        t=s[1]**2*W**2
        u=isqrt(t//den)
        r[1]=min(r[1],u+int(u*u*den<t))
        if r[0]>r[1]: return None
        c[0]=max(c[0],isqrt(max(0,W**2*(r[0]**2-s[1]**2)//r[0]**2)))
        s[0]=max(s[0],isqrt(r[0]**2*den//W**2))
        # Also impose |T e3|>=1, rounding necessary lower bounds DOWN.
        bmax=max(map(abs,b))
        s[0]=max(s[0],isqrt(max(0,((W**2-bmax**2)*W**2-(r[1]*c[1])**2)//W**2)))
        bmin=isqrt(max(0,((W**2-s[1]**2)*W**2-(r[1]*c[1])**2)//W**2))
        if b[0]>=0: b[0]=max(b[0],bmin)
        elif b[1]<=0: b[1]=min(b[1],-bmin)
        if any(lo>hi for lo,hi in (a,b,c,r,s)): return None
    if s[1]**2*W**2<r[0]**2*(W**2-c[1]**2): return None
    return tuple(map(tuple,(a,b,c,r,s)))

@lru_cache(maxsize=1024)
def shape(raw):
    bx=contract(raw)
    if bx is None: return None
    a,b,c,r,s=np.array(list(product(*bx)),dtype=np.int64).T[:,:,None]
    n,m,k=V[:,None,:]
    u=W*m-a*n
    parts=[((W*n+a*m+b*k,W),(r*(W*m+c*k),W*W),(s*k,W)),
           ((n,1),(u,r),(W*W*k-W*b*n-c*u,W*s))]
    truth=np.ones(len(tests)+1,dtype=bool)
    bounds=[];eu=[]
    for group,(ii,p,q) in zip(parts,gi):
        # The first dual coordinate is CONSTANT on the 32 corners.
        # Broadcast it explicitly before stacking; this fixes turn 12.
        vals=[np.broadcast_to(z,(32,len(vs))) for z,h in group]
        low=np.stack([S*z//h for z,(_,h) in zip(vals,group)],-1)
        high=np.stack([ceildiv(S*z,h) for z,(_,h) in zip(vals,group)],-1)
        # Tn and T^-T n are multi-affine in the shape parameters (use
        # reciprocal r,s for the latter). Squared norm is separately convex.
        n2=(np.maximum(-low[:,:13],high[:,:13])**2).sum(2).max(0)
        if not bounds and int(n2.min())<S*S: return None
        eu.extend(isqrt(3*int(z)-1)+1 if z else 0 for z in n2)
        l,h=low.min(0),high.max(0)
        z=np.minimum(np.minimum(l[p]*l[q],l[p]*h[q]),np.minimum(h[p]*l[q],h[p]*h[q]))
        truth[ii]=z.sum(1)>=0
        bounds.append((l[:13],h[:13]))
    l,h=(np.ascontiguousarray(np.concatenate(x).T) for x in zip(*bounds))
    return bx,l,h,np.array(eu),np.flatnonzero(truth[ix].all(1))

def inside(N,c):
    mn=[max(0,i,-i-1) for i in c]
    return (N+max(mn))**2<=2*N*N and sum(mn)<=N

@lru_cache(maxsize=1536)
def rotation(N,c):
    assert N<=2048 and all(-N//2<=t<N//2 for t in c)
    # These are tensor Bernstein coefficients, not point values. Mixed
    # monomials multiply degree-elevated linear coefficients on distinct
    # axes; the middle coefficient of the square on [l,h] is l*h.
    x,y,z=[2*i+t for i,t in zip(c,GRID)]
    X,Y,Z=[4*(i+(t==2))*(i+(t>=1)) for i,t in zip(c,GRID)]
    w=2*N; w2=w*w
    H=w2+X+Y+Z
    assert (H>0).all()
    M=np.stack([w2+X-Y-Z,2*(x*y-w*z),2*(x*z+w*y),
                2*(x*y+w*z),w2-X+Y-Z,2*(y*z-w*x),
                2*(x*z-w*y),2*(y*z+w*x),w2-X-Y+Z],-1).reshape(27,3,3)
    v=DIR@M
    return np.maximum(v,0),np.minimum(v,0),H

def masks(pos,neg):
    def pack(a,b):
        return np.bitwise_and.reduce(np.where(a,BITS,0).astype(np.uint8)|
                                     np.where(b,~BITS,0).astype(np.uint8),axis=-1)
    p,m=pack(pos,neg),pack(neg,pos)
    return np.concatenate([p[:,:13],m[:,:13],p[:,13:],m[:,13:],
                           np.full((len(p),1),255,dtype=np.uint8)],1)
def match(m,r):
    return ((m[...,r[0]]&m[...,r[1]]&m[...,r[2]])!=0)&((m[...,r[3]]&m[...,r[4]]&m[...,r[5]])!=0)

signrules=[];signindex={}
def signedleaf(atom,minus,plus):
    key=(atom,minus,plus)
    if key not in signindex:
        assert len(signrules)<62500
        signindex[key]=2000+len(signrules);signrules.append(key)
    return signindex[key]

def evaluate(raw,N,cs):
    out=np.full(len(cs),65000,dtype=np.uint16)
    good=np.array([j for j,c in enumerate(cs) if inside(N,c)],dtype=int)
    if not len(good):return out
    data=shape(raw)
    if data is None:out[good]=65001;return out
    bx,l,h,eu,active=data
    p,m,den=(np.stack(z) for z in zip(*(rotation(N,cs[j]) for j in good)))
    den=den[:,:,None,None]
    # For each of 27 coefficient matrices, range over the shape-vector
    # rectangle exactly. Only THEN take the union over rotation coefficients.
    assert 6*max(int(p.max()),-int(m.min()))*max(int(abs(l).max()),int(abs(h).max()))<2**63
    lo=((p@l+m@h)//den).min(1)
    hi=ceildiv(p@h+m@l,den).max(1)
    lens=np.minimum(eu,np.maximum(-lo[:,:4],hi[:,:4]).max(1))
    i,j=lens[:,:13].argmin(1),lens[:,13:].argmin(1)
    t=np.arange(len(good))
    ok=lens[t,i]*lens[t,13+j]<=3*S*S
    out[good]=np.where(ok,1+13*i+j,0)
    live=np.flatnonzero(~ok)
    if not len(live) or not len(active): return out
    lo,hi=lo[live,4:].transpose(0,2,1),hi[live,4:].transpose(0,2,1)
    fixed=masks(lo>=0,hi<=0)
    R=RIDS[:,active]
    yes=match(fixed,R)
    ix=yes.argmax(1); ok=yes[np.arange(len(ix)),ix]
    out[good[live[ok]]]=170+active[ix[ok]]
    possible=masks(hi>=0,lo<=0)
    for t in np.flatnonzero(~ok):
        sel=np.flatnonzero(match(possible[t],R))
        if not len(sel):continue
        r=R[:,sel]
        # A one-sign branch can only complete a rule whose ambiguous
        # required coordinates all refer to that one atom. Try their union.
        amb=[set(3*v+k for k in range(3) if lo[t,v,k]<0<hi[t,v,k]) for v in range(26)]
        amb=amb[:13]*2+amb[13:]*2+[set()]
        keys=set()
        for col in r.T:
            u=set().union(*(amb[k] for k in col))
            if len(u)==1:keys.update(u)
        for atom in sorted(keys):
            v,k=divmod(atom,3)
            side,j=divmod(v,13);idx=26*side+j
            br=[]
            for positive in (False,True):
                P=lo[t,v]>=0;M=hi[t,v]<=0
                P[k],M[k]=positive,not positive
                z=fixed[t].copy()
                for a,pp,mm in ((idx,P,M),(idx+13,M,P)):
                    z[a]=np.bitwise_and.reduce(np.where(pp,BITS,0).astype(np.uint8)|
                                               np.where(mm,~BITS,0).astype(np.uint8))
                vv=np.flatnonzero(match(z,r))
                if not len(vv):break
                br.append(int(active[sel[vv[0]]]))
            if len(br)==2:
                out[good[live[t]]]=signedleaf(atom,*br)
                break
    return out

root=tuple((a*256,b*256) for a,b in [(216,288),(-288,-216),(144,216),(504,540),(540,560)])
target=(-7,-6,1)
assert shape(root) is not None
assert np.array_equal(evaluate(root,16,[target,target]),np.repeat(evaluate(root,16,[target]),2))

def build(cs,maxlev,limit,seconds):
    start=time.monotonic()
    signrules.clear();signindex.clear()
    layer=[(root,16,c) for c in cs]
    stream=[];counts=Counter();gaps=[];lev=0
    while layer:
        buckets=defaultdict(list)
        for k,(b,n,c) in enumerate(layer):buckets[b,n].append(k)
        ids=np.zeros(len(layer),dtype=np.uint16)
        for (b,n),kk in buckets.items():
            for j in range(0,len(kk),24):
                t=kk[j:j+24]
                ids[t]=evaluate(b,n,[layer[i][2] for i in t])
        stop=lev>=maxlev or sum(counts.values())+len(layer)>=limit or time.monotonic()-start>=seconds
        nxt=[]
        for t in np.flatnonzero(ids==0):
            b,n,c=layer[t]
            if stop:gaps.append(layer[t]);continue
            bx=shape(b)[0]
            spans=[w*(h-l) for w,(l,h) in zip((1,1,1,2,2),bx)]
            axis=max(range(5),key=spans.__getitem__)
            if 3*W>=n*spans[axis] and n<2048:
                ids[t]=65105
                nxt.extend((b,2*n,tuple(2*i+v for i,v in zip(c,u))) for u in CH)
            else:
                lo,hi=b[axis];m=sum(bx[axis])//2
                if not lo<m<hi:gaps.append(layer[t]);continue
                ids[t]=65100+axis
                # Both closed children partition the complete raw interval;
                # a contraction is only used to choose the splitting plane.
                assert lo<m<hi
                nxt.extend((b[:axis]+(interval,)+b[axis+1:],n,c) for interval in ((lo,m),(m,hi)))
        counts.update(map(int,ids));stream.append(ids.astype("<u2").tobytes())
        if not nxt:break
        layer=nxt;lev+=1
    shape_splits=sum(counts[k] for k in range(65100,65105))
    octs=counts[65105]
    assert len(cs)+shape_splits+7*octs==sum(counts.values())-shape_splits-octs
    print("depth",lev,"roots",len(cs),"KZ",counts[65001],"chart",counts[65000],
          "direct",sum(v for k,v in counts.items() if 1<=k<=169),
          "hull",sum(v for k,v in counts.items() if 170<=k<2000),
          "sign",sum(v for k,v in counts.items() if 2000<=k<65000),
          "shape splits",shape_splits,"octree splits",octs,"gap",len(gaps),flush=True)
    raw=struct.pack("<I",len(signrules))+b"".join(struct.pack("<HHH",*v) for v in signrules)+b"".join(stream)
    comp=zlib.compress(raw,9)
    print("BFS u16le artifact with sign dictionary:",len(comp),"compressed bytes; SHA256",
          hashlib.sha256(raw).hexdigest(),flush=True)
    if len(comp)<=6000:print("base85(zlib):",base64.b85encode(comp).decode(),flush=True)
    return gaps

def midpoint(g):
    b,N,c=g
    a,b0,c0,r,s=[F(lo+hi,2*W) for lo,hi in b]
    x,y,z=(2*i+1 for i in c);w=2*N
    R=((w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)),
       (2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)),
       (2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z))
    U=[tuple(F(dot(row,v)) for row in R) for v in ((1,0,0),(a,r,0),(b0,r*c0,s))]
    scale=lcm(*(v.denominator for col in U for v in col))
    B=[tuple(int(scale*v) for v in col) for col in U]
    h=gcd(*(v for col in B for v in col))
    B=[tuple(v//h for v in col) for col in B]
    C=[cross(B[i-2],B[i-1]) for i in range(3)]
    d=dot(B[0],C[0])
    assert d>0 and all(dot(B[i],C[j])==d*(i==j) for i,j in product(range(3),repeat=2))
    def sv(A,U):
        bds=[min(sum(map(abs,v)) for v in A)*max(map(abs,t))//d for t in U]
        return min((sum(abs(dot(n,row)) for row in zip(*A)),n)
                   for n in product(*(range(-i,i+1) for i in bds)) if n>(0,0,0)),bds
    (p,n),pb=sv(B,C);(q,m),qb=sv(C,B)
    return F(p*q,d),(B,d,p,q,n,m,pb,qb)

for cs,depth,limit,seconds in [([target],24,70000,48),(list(product(range(-8,8),repeat=3)),19,120000,112)]:
    gaps=build(cs,depth,limit,seconds)
    if not gaps:
        print("Entire continuous root selection covered at exactly 3.",flush=True)
    else:
        chosen=[gaps[k] for k in sorted({i*(len(gaps)-1)//max(1,min(128,len(gaps))-1) for i in range(min(128,len(gaps)))})]
        best=None
        for g in chosen:
            val,cert=midpoint(g)
            if val>3:print("COUNTEREXAMPLE:",g,val,cert,flush=True)
            if best is None or val>best[0]:best=(val,g,cert)
        print("Exactly enumerated",len(chosen),"remaining gap centers. Largest product, box and integer certificate:",
              best,flush=True)
```
