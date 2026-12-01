```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, frexp, lcm, prod, sqrt
from random import Random
from time import monotonic
import numpy as np
import sympy as sp

def evaluator(n):
    r = n-4
    X = 1 << ((factorial(n)<<n).bit_length()+2)
    D = [(-1)**u*((X**(u+1)-1)//(X-1)) for u in range(r+1)]
    V = [(-X)**u for u in range(r+1)]
    @cache
    def inc(b):
        return comb(sum(b)-1,b[0]-1)*factorial(b[0])*inc(b[1:]) if b else 1
    @cache
    def pre(b):
        return -sum(D[len(b)-i]*comb(sum(b),sum(b[:i]))*inc(b[i:])*pre(b[:i])
                    for i in range(len(b))) if b else 1
    W = {}
    for i in range(r,0,-1):
        for j in range(r,i-1,-1):
            b = tuple(1+(k==i)+(k==j)+2*(k==r) for k in range(1,r+1))
            s = [0]
            for z in b:
                s.append(s[-1]+z)
            e = [z-k for k,z in enumerate(s)]
            v = Q(sum((V[r-k]-D[r-k])*comb(n,s[k])*inc(b[k:])*pre(b[:k])
                      for k in range(r)),2*prod(b))
            v -= sum(e[u]*(e[w]-1)*W[u,w] for u in range(i,r+1)
                     for w in range(max(j,u),r+1) if (u,w)!=(i,j))
            W[i,j] = v/(e[i]*(e[j]-1))
    den = lcm(*(w.denominator for w in W.values()))
    wi = {k:int(w*den) for k,w in W.items()}
    f = [factorial(i) for i in range(n+1)]
    C = {}
    for p in range(3,n-1):
        for l in range(2,p):
            v = sum((f[l-2]//f[l+1-J])*(f[p-J]//f[p+1-K])*f[n-K]*wi[n-K,n-1-J]
                    for J in range(3,l+2) for K in range(J+1,p+2))
            C[32*p+l] = l*(l-1)*(p-l)*(n-p)*v

    def get(sig):
        a,b = divmod(sum(C[k]*m for k,m in sig),den*f[n])
        assert b==0
        h=[]
        for _ in range(r):
            a,c=divmod(a,X)
            h.append(c)
        assert not a and h==h[::-1]
        g=[]
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
        return tuple(g)
    return get

def separators(g):
    roots=np.roots(np.array(g[::-1],dtype=float)/max(g))
    assert all(v.imag==0 and v.real<0 for v in roots)
    a=sorted(-v.real for v in roots)
    cuts=[]
    for lo,hi in zip(a,a[1:]):
        v=sqrt(lo*hi)
        step=2.0**(frexp(v)[1]-5)
        cuts.append(-Q.from_float(round(v/step)*step))
    assert all(0>b>c for b,c in zip(cuts,cuts[1:]))
    return cuts

def signs(g,cuts):
    out=[g[0]]
    for j,t in enumerate(cuts,1):
        v,s=g[-1],1
        for c in reversed(g[:-1]):
            s*=t.denominator
            v=v*t.numerator+c*s
        out.append((-1)**j*v)
    return out+[g[-1]]

def indices(mask):
    while mask:
        b=mask & -mask
        yield b.bit_length()-1
        mask ^= b

def geometry(q):
    pts=[(0,)*i+(1,)+u for i in range(4) for u in product(range(q),repeat=3-i)]
    ids={v:i for i,v in enumerate(pts)}
    a=np.array(pts,dtype=np.int16)
    inc=(a@a.T)%q==0
    masks=[int.from_bytes(v.tobytes(),"little") for v in np.packbits(inc,axis=1,bitorder="little")]
    line_normals={v&w for i,v in enumerate(masks) for w in masks[:i]}
    lp=np.array([list(indices(k)) for k in sorted(line_normals)],dtype=np.int32)
    pl=[[] for _ in pts]
    for i,(p,h) in enumerate(lp[:,:2]):
        line=masks[p]&masks[h]
        assert line.bit_count()==q+1
        for k in indices(line):
            pl[k].append(i)
    pl=np.array(pl,dtype=np.int32)
    assert lp.shape==(len(pts)*(q*q+q+1)//(q+1),q+1)
    A,B=ids[0,0,0,1],ids[1,0,0,q-1]
    return pts,ids,inc,masks,lp,pl,A,B,np.any(lp==A,axis=1),np.any(lp==B,axis=1)

def side(rng,q,z,p,t,m,num):
    # Plant num m-point lines through an affine center, allowing one to
    # pass through the distinguished common point at infinity.
    dirs=[(1,i) for i in range(q)]+[(0,1)]
    chosen=rng.sample(dirs,num)
    if t and num and (1,0) not in chosen and rng.randrange(2):
        chosen[0]=(1,0)
    x,y=rng.randrange(q),rng.randrange(q)
    S=set()
    for dx,dy in chosen:
        need=m-int(t and (dx,dy)==(1,0))
        for u in [0]+rng.sample(range(1,q),need-1):
            S.add(((x+u*dx)%q,(y+u*dy)%q))
    assert len(S)<=p-t
    rest=[(i,j) for i in range(q) for j in range(q) if (i,j) not in S]
    S.update(rng.sample(rest,p-t-len(S)))
    return sorted(S)

def extension(rng,q,A,B,ext):
    # Every additional point is placed on an actual mixed secant of A,B.
    # This deliberately violates the generic-exterior assumption.
    pairs=list(product(A,B))
    rng.shuffle(pairs)
    S=set()
    for (x,y),(u,v) in pairs:
        dx,dy=(u-x)%q,(v-y)%q
        opts=[(1,(x+z*dx)%q,(y+z*dy)%q,z) for z in range(2,q)]
        k=pow(next(a for a in (dx,dy,1) if a),-1,q)
        opts.append((0,k*dx%q,k*dy%q,k))
        opts=[a for a in opts if a not in S]
        if opts:
            S.update(rng.sample(opts,min(ext-len(S),rng.randint(1,len(opts)))))
        if len(S)==ext:
            return S
    return None

start=monotonic()
fields=(3,5,7,11)
geoms={q:geometry(q) for q in fields}
tot=Counter()
minimum=(Q(1),None)
printed=False
for n in range(14,31):
    get=evaluator(n)
    U=get(((32*3+2,3*comb(n,3)),))
    cuts=separators(U)
    us=signs(U,cuts)
    assert min(us)>0
    c2=np.array([comb(i,2) for i in range(n+1)])
    c3=np.array([comb(i,3) for i in range(n+1)])
    seen={}
    groups=defaultdict(dict)
    cnt=Counter()
    for q in fields:
        pts,ids,inc,masks,lp,pl,ai,bi,inA,inB=geoms[q]
        for t in (0,1):
            rng=Random(7300000+100*n+2*q+t)
            small=max(5,n//5)
            for rep in range(100):
                lo=max(1,n+t-2*(q*q+t))
                hi=min(n//2,n+t-2*small)
                if lo>hi:
                    continue
                ext=rng.randint(lo,hi)
                inside=n+t-ext
                p=rng.randint((inside+1)//2,min(inside-small,q*q+t))
                b=inside-p
                mmax=min(q,(p+1-t)//2,b-1)
                if mmax<3:
                    continue
                m=rng.randint(3,mmax)
                for k in (1,2):
                    A=side(rng,q,0,p,t,m,k)
                    B=side(rng,q,1,b,t,m,2-k)
                    out=extension(rng,q,A,B,ext)
                    if out is None:
                        continue
                    coords=({(1,x,y,0) for x,y in A}|{(1,x,y,1) for x,y in B}|out|
                            ({(0,1,0,0)} if t else set()))
                    s=sorted(ids[v] for v in coords)
                    assert len(s)==n
                    pc=inc[s].sum(axis=0,dtype=np.int16)
                    assert pc[ai]==p and pc[bi]==b
                    if pc.max()>n-2:
                        continue
                    lc=np.bincount(pl[s].ravel(),minlength=len(lp))
                    if lc[inA].max()==p or lc[inB].max()==b:
                        continue
                    # Exclude EVERY two-plane cover, not just the marked one.
                    sm=sum(1<<i for i in s)
                    cover=False
                    for pa in np.flatnonzero(2*pc>=n):
                        allp=(1<<len(pts))-1
                        for i in indices(sm & ~masks[pa]):
                            allp &= masks[i]
                            if not allp:
                                break
                        if allp:
                            cover=True
                            break
                    if cover:
                        cnt["excluded covers"]+=1
                        continue
                    lid=np.flatnonzero(lc>=2)
                    l=lc[lid]
                    adj=lp[lid]
                    pp=pc[adj]
                    good=pp>l[:,None]
                    hyp=np.unique(adj[good])
                    bins=np.bincount((32*pp+l[:,None])[good])
                    keys=np.flatnonzero(bins)
                    sig=tuple((int(key),int(bins[key])) for key in keys)
                    assert c2[l].sum()==comb(n,2)
                    assert c3[pc[hyp]].sum()-sum(comb(key%32,3)*v for key,v in sig)==comb(n,3)-c3[l].sum()
                    cnt["noncovered t="+str(t)]+=1
                    h=int(l.max())
                    na,nb=int(np.sum(inA & (lc==h))),int(np.sum(inB & (lc==h)))
                    if sig not in seen:
                        g=get(sig)
                        seen[sig]=g
                        ss=signs(g,cuts)
                        if min(ss)<=0:
                            cnt["outside uniform cuts"]+=1
                            y=sp.Symbol("y")
                            pol=sp.Poly.from_list(list(g[::-1]),y).sqf_part()
                            neg=pol.count_roots(-sp.oo,0)
                            if neg!=pol.degree():
                                print("SUSPECT: rebuild as dual of columns",sorted(coords),"over GF",q,
                                      "N",sig,"gamma",g,"sqfree degree/negative",pol.degree(),neg,flush=True)
                                raise SystemExit
                        for j,(v,u) in enumerate(zip(ss,us)):
                            if v*minimum[0].denominator < u*minimum[0].numerator:
                                minimum=Q(v,u),(n,q,t,p,b,ext,h,j)
                    if na+nb>=2:
                        bucket=groups[q,t,p,b,h,na+nb]
                        kind="split" if na and nb else "concentrated"
                        if kind not in bucket:
                            bucket[kind]=(s,seen[sig],na,nb)
                        if not printed and len(bucket)==2:
                            print("matched noncovered pair (n,field,t,p,b,ext,h,#marked h-lines)",
                                  (n,q,t,p,b,ext,h,na+nb),
                                  {key:(sorted(pts[i] for i in sx),ga,aa,bb)
                                   for key,(sx,ga,aa,bb) in bucket.items()},flush=True)
                            printed=True
    cnt["matched buckets"]=sum(len(v)==2 for v in groups.values())
    cnt["signatures"]=len(seen)
    cnt["polynomials"]=len(set(seen.values()))
    tot.update(cnt)
    print(n,dict(cnt),"elapsed",round(monotonic()-start,1),flush=True)
print("TOTAL",dict(tot),"smallest exact signed ratio",minimum,flush=True)
```
