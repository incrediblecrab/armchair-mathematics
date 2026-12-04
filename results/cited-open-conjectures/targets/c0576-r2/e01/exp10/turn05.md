```python
import numpy as np
from itertools import combinations
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import inf
from scipy.optimize import linprog

# Freeze every distinct height profile at a fixed point in turn 4.
# Re-test it at ALL n, not just the n that produced the fixed point.
pts = list(range(1,16))
lines = sorted({tuple(sorted((p,q,p^q))) for p,q in combinations(pts,2)})
planes = [tuple(p for p in pts if (p&t).bit_count()%2==0) for t in pts]
L = np.array(lines)-1
LI = np.array([[int(p in l) for p in pts] for l in lines])
HI = np.array([[int(p in H) for p in pts] for H in planes])
J = np.array([[int(set(l)<=set(H)) for l in lines] for H in planes])
star = np.array([np.flatnonzero(col) for col in LI.T])
above = np.array([np.flatnonzero(col) for col in J.T])
pencil = np.array([[[i for i,l in enumerate(lines) if p in l and set(l)<=set(H)]
                    for p in H] for H in planes])
gens = [[((p<<1)&15)|(p>>3) for p in pts],
        [p^(2 if p&1 else 0) for p in pts],
        [(p&12)|((p&1)<<1)|((p&2)>>1) for p in pts]]
seen,reps = {0},[]
for m in range(1,32768):
    if m in seen: continue
    orbit,stack={m},[m]
    while stack:
        x=stack.pop()
        for perm in gens:
            y=sum(1<<(perm[i]-1) for i in range(15) if x>>i&1)
            if y not in orbit: orbit.add(y); stack.append(y)
    seen.update(orbit); reps.append(m)
assert len(reps)==45
masks=np.repeat(reps,51)
labels=np.tile(np.arange(51),45)
seeds=((masks[:,None]>>np.arange(15))&1).astype(np.int32)
mixed=np.eye(51,dtype=np.int32)[labels]

def line_min(vals,x,n,a):
    s=np.sort(vals,axis=-1)[...,::-1].cumsum(axis=-1,dtype=np.int32)
    y=np.zeros_like(x)
    if n>=2: y=np.maximum(y,(n*x-a+n-2)//(n-1))
    for j in range(1,s.shape[-1]+1):
        v=s[...,j-1]
        if j>=2: y=np.maximum(y,(v-a+j-2)//(j-1))
        k=n+j
        if k>=2: y=np.maximum(y,(v+n*x-a+k-2)//(k-1))
    return y

source={}
fixed=0
for n in (3,4,5):
    for t in range(2,7):
        for a in (2*t-1,2*t,2*t+1):
            for h in (t-1,t,t+1):
                ids=np.arange(len(masks))
                b=t*seeds
                f,e,g=h*mixed[:,:35],h*mixed[:,35:50],h*mixed[:,50]
                while len(ids):
                    c=line_min(b[:,above],f,n,a)
                    d=line_min(f[:,star],e,n-1,a)
                    z=line_min(e,g,n-2,a)
                    keep=((c[:,star].sum(2)+n*d).max(1)<=a)&(d.sum(1)+(n-1)*z<=a)
                    if not keep.any(): break
                    ids,b,f,e,g,c,d,z=[v[keep] for v in (ids,b,f,e,g,c,d,z)]
                    bn=np.maximum(b,c[:,pencil].sum(3).max(2))
                    fn=np.maximum(f,np.maximum(c+d[:,L].max(2),d[:,L].sum(2)))
                    en=np.maximum(e,np.maximum(2*d,d+z[:,None]))
                    gn=np.maximum(g,2*z)
                    done=~((bn!=b).any(1)|(fn!=f).any(1)|(en!=e).any(1)|(gn!=g))
                    if done.any():
                        raw=np.column_stack((np.full(len(ids),a),c,d,z,b,f,e,g))[done]
                        assert raw.min()>=0 and raw.max()<256
                        fixed+=len(raw)
                        for row,i in zip(raw.astype(np.uint8),ids[done]):
                            source.setdefault(row.tobytes(),(n,t,h,int(masks[i]),int(labels[i])))
                    ids,b,f,e,g=[v[~done] for v in (ids,bn,fn,en,gn)]
assert fixed==62399
keys=list(source)
print("fixed points, unique frozen profiles",fixed,len(keys),flush=True)

def c2(x): return x*(x-1)//2
def c3(x): return x*(x-1)*(x-2)//6
def unpack(X):
    return X[...,0],X[...,1:36],X[...,36:51],X[...,51],X[...,52:67],X[...,67:102],X[...,102:117],X[...,117]
def evaln(U,n):
    a,c,d,z,b,f,e,g=U
    n2,n3=c2(n),c3(n)
    v=a**3-(b**3).sum(1)-n*(f**3).sum(1)-n2*(e**3).sum(1)-n3*g**3
    q=c3(a-1)-c3(b).sum(1)-n*c3(f).sum(1)-n2*c3(e).sum(1)-n3*c3(g)
    ts=(b[:,above].sum(2)+n*f,f[:,star].sum(2)+(n-1)*e,(e.sum(1)+(n-2)*g)[:,None])
    lower=np.maximum((c[:,star].sum(2)+n*d).max(1),d.sum(1)+(n-1)*z)
    for mu,k,T,x in zip((1,n,n2),(n+3,n+6,n+13),ts,(c,d,z[:,None])):
        v+=mu*(3*(T-a[:,None])*x*x-2*(k-1)*x**3).sum(1)
        q+=mu*((T+1-a[:,None])*c2(x)-(k-1)*((x**3-x)//3)).sum(1)
        lower=np.maximum(lower,(T-(k-1)*x).max(1))
    return v,q,lower

# Isolate positive integer intervals exactly by the sign of the forward
# difference, binary search on each monotone piece, and a Cauchy tail bound.
def hor(p,x):
    v=0
    for b in reversed(p): v=v*x+b
    return v
def finite(p,l,r):
    if l>r: return []
    if len(p)==1: return [(l,r)] if p[0]>0 else []
    delta=tuple(sum(p[i]*((1,),(1,1),(1,2,1),(1,3,3,1))[i][j]
                    for i in range(j+1,len(p))) for j in range(len(p)-1))
    cuts={l,r+1}
    for i,j in finite(delta,l,r-1): cuts.update((i,j+1))
    cuts=sorted(cuts)
    ans=[]
    for i,j in zip(cuts,cuts[1:]):
        j-=1
        left,right=hor(p,i)>0,hor(p,j)>0
        if not (left or right): continue
        if left!=right:
            u,v=i,j
            while v-u>1:
                mid=(v+u)//2
                if (hor(p,mid)>0)==left: u=mid
                else: v=mid
            if left: j=u
            else: i=v
        if ans and ans[-1][1]+1==i: ans[-1]=(ans[-1][0],j)
        else: ans.append((i,j))
    return ans
@lru_cache(None)
def pos(p):
    while len(p)>1 and p[-1]==0: p=p[:-1]
    R=3+max((abs(x)//abs(p[-1]) for x in p[:-1]),default=0)
    return tuple((i,inf if j==R else j) for i,j in finite(p,3,R))
def coeff(y):
    f0,f1,f2,f3=y
    d1=f1-f0; d2=f2-2*f1+f0; d3=f3-3*f2+3*f1-f0
    return np.column_stack((6*f0,6*d1-3*d2+2*d3,3*d2-3*d3,d3))
def intersect(s,t):
    return tuple((max(i,k),min(j,l)) for i,j in s for k,l in t if max(i,k)<=min(j,l))

counts=Counter()
negative=[]
boundary=[]
numbers=Counter()
for start in range(0,len(keys),1000):
    kk=keys[start:start+1000]
    X=np.frombuffer(b''.join(kk),dtype=np.uint8).reshape(-1,118).astype(np.int64)
    U=unpack(X)
    a,c,d,z,b,f,e,g=U
    pure=(f==c).all(1)&~(d.any(1)|z.astype(bool)|e.any(1)|g.astype(bool))
    vs,qs,_=zip(*(evaln(U,n) for n in range(4)))
    pv,pq=coeff(vs),coeff(qs)
    domains=[]
    for u,w in zip(pv,pq):
        dom=intersect(pos(tuple(map(int,u))),pos(tuple(map(int,-w))))
        domains.append(dom)
        counts["has sign-passing integer n"]+=bool(dom)
        counts["has infinite sign-passing tail"]+=bool(dom and dom[-1][1]==inf)
    for n in range(3,16):
        V,Q,lower=evaln(U,n)
        sign=(V>0)&(Q<0)
        assert np.array_equal(sign,[any(i<=n<=j for i,j in dom) for dom in domains])
        # A nonpure profile has n<=a+2 by an incident point or line
        # bound: respectively d>0, z>0, f>c, e>0, or g>0. All incident
        # plane heights are >= their line height by construction.
        applicable=(~pure&(n<=a+2))|(pure&(n==3))
        good=applicable&(a>=lower)
        for j in np.flatnonzero(sign&good):
            negative.append((kk[j],n,int(V[j]),int(Q[j]),domains[j],bool(pure[j])))
            numbers[n]+=1
        if n==3:
            for j in np.flatnonzero(good&~pure&(V>0)&(Q==0)):
                boundary.append((kk[j],n,int(V[j]),0))
print("exact sign isolation",dict(counts))
print("distinct local survivors, by n (pure counted once)",dict(numbers),
      "pure",sum(x[-1] for x in negative),"genuinely mixed n=3 boundary profiles",len(boundary),flush=True)

# Exact cover tests. HiGHS merely proposes witnesses: check ALL primal
# and dual inequalities and equality of objectives over the rationals.
def cover(M,h,price):
    h=np.asarray(h,dtype=int)
    keep=h>0
    if not keep.any(): return Fraction(0)
    M,h=np.asarray(M,dtype=int)[keep],h[keep]
    price=np.asarray(price,dtype=int)
    res=linprog(price,A_ub=-M,b_ub=-h,bounds=(0,None),method="highs")
    assert res.success
    rat=lambda v:[Fraction(float(i)).limit_denominator(1000000) for i in v]
    x,y=rat(res.x),rat(-res.ineqlin.marginals)
    assert min(x+y)>=0
    assert all(sum(int(k)*v for k,v in zip(row,x) if k)>=int(rhs) for row,rhs in zip(M,h))
    assert all(sum(int(k)*v for k,v in zip(col,y) if k)<=int(cost) for col,cost in zip(M.T,price))
    v=sum(int(c)*s for c,s in zip(price,x))
    assert v==sum(int(k)*s for k,s in zip(h,y))
    return v

def aug(M,j): return np.column_stack((M,np.full(len(M),j,dtype=int)))
I=np.eye(15,dtype=int); O=np.zeros((1,15),dtype=int)
ME=np.vstack((aug(LI,0),aug(I,1),aug(O,2),aug(HI,0),aug(LI,1),aug(I,2),aug(O,3)))
MN=np.vstack((aug(LI,0),aug(I,1),aug(O,2)))
corestar=[]
for p,S in enumerate(star):
    H=np.flatnonzero(HI[:,p])
    T=J[H][:,S]
    M=np.vstack((aug(T,0),aug(np.eye(7,dtype=int),1),aug(np.zeros((1,7),dtype=int),2)))
    corestar.append((S,H,T,M))
ML=np.vstack((np.array([1,1,1,0]),aug(np.eye(3,dtype=int),1)))
MP=np.array([[1,1],[0,2]])
def nef(key,n):
    a,c,d,z,b,f,e,g=unpack(np.frombuffer(key,dtype=np.uint8).astype(int))
    budget=int(a)
    h=np.r_[c,d,z,b,f,e,g]
    value=cover(ME,h,[1]*15+[n])
    if value>budget: return "empty",value
    empty=value
    # In a {p} flag the disjoint pieces L\p already need mass c_L;
    # cover the residual plane heights, with that base mass removed.
    base=int(d.sum()+(n-1)*z)
    value=base+cover(MN,np.r_[f-LI@d,e-d-z,g-2*z],[1]*15+[n-1])
    if value>budget: return "new-point",value
    mx=max(empty,value)
    for p,(S,H,T,M) in enumerate(corestar):
        base=int(c[S].sum()+n*d[p])
        res=np.r_[b[H]-T@c[S],f[S]-c[S]-d[p],e[p]-2*d[p]]
        assert res.min()>=0
        value=base+cover(M,res,[1]*7+[n])
        if value>budget: return "core-point "+str(p+1),value
        mx=max(mx,value)
    # Below each plane, nonnegative point weights have to cover its
    # line heights at that plane's budget. All {p,H} pencil inequalities
    # hold by closure; the {L} bounds were screened before these LPs.
    for i in range(15):
        ll=np.flatnonzero(J[i])
        value=cover(LI[ll][:,np.flatnonzero(HI[i])],c[ll],[1]*7)
        if value>int(b[i]): return "inside core plane "+str(i),value
    for i in range(35):
        value=cover(ML,np.r_[c[i],d[L[i]]],[1]*4)
        if value>int(f[i]): return "inside mixed line-plane "+str(i),value
    for i in range(15):
        value=cover(MP,[d[i],z],[1,2])
        if value>int(e[i]): return "inside mixed point-plane "+str(i),value
    assert 3*z<=2*g
    lm=max((b[above].sum(1)+n*f-(n+2)*c).max(),
           (f[star].sum(1)+(n-1)*e-(n+5)*d).max(),e.sum()+(n-2)*g-(n+12)*z)
    assert lm<=a
    return "nef",max(mx,int(lm))

def pack(key):
    a,c,d,z,b,f,e,g=unpack(np.frombuffer(key,dtype=np.uint8).astype(int))
    sp=lambda v:[(int(i),int(v[i])) for i in np.flatnonzero(v)]
    return (int(a),sp(c),sp(d),int(z),sp(b),sp(f),sp(e),int(g))
failed=Counter()
examples={}
for key,n,V,Q,dom,pure in sorted(negative,key=lambda row:(row[3],row[1],row[0])):
    tag,value=nef(key,n)
    kind=tag.split()[0]
    failed[kind]+=1
    if kind not in examples or kind=="nef":
        rec=(n,V,Q,dom,tag,str(value),source[key],pack(key))
        examples[kind]=rec
        if kind=="nef": print("COUNTEREXAMPLE",rec)
print("exact first flag verdicts",dict(failed))
for k,rec in examples.items(): print("example",rec)

# Find a sharp, actually nef boundary control whose cubic depends on
# the added elements. Prefer low a and a short reconstruction.
boundary.sort(key=lambda t:(t[0][0],sum(bool(v) for v in t[0]),t[0]))
tries=Counter()
for key,n,V,Q in boundary:
    tag,value=nef(key,n)
    tries[tag.split()[0]]+=1
    if tag=="nef":
        U=unpack(np.frombuffer(key,dtype=np.uint8).reshape(1,-1).astype(np.int64))
        probes=[tuple(int(x[0]) for x in evaln(U,j)[:2]) for j in (3,4,5,6)]
        print("certified mixed boundary: n,V,Q,least nef a,source,(a,c,d,z,b,f,e,g),probes n=3..6",
              n,V,Q,str(value),source[key],pack(key),probes)
        break
print("boundary tests before stopping",dict(tries))
```
