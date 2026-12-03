```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import minimize

# Revisit the 52 unresolved rank-two overlap majority-5 switches.
# A located hole is an actual point of BOTH affine flats. Although it is
# not supported, translating it by an even XOR of axes of EITHER side gives
# another point of that flat. Close under these operations before charging
# the surviving masks. Everything here uses homogenized spectral points.

def shapes():
    return [(x,y,z) for x in range(6) for y in range(6-x) for z in range(6-x-y)
            if (x>0)+(y>0)+(z>0)>=2]

def canonical(a,b):
    return (a,b)==min((tuple(t[i] for i in p),tuple(u[i] for i in p))
                      for t,u in ((a,b),(b,a)) for p in permutations(range(3)))

def embed(a):
    cols=[j for j,c in enumerate(a,1) for _ in range(c)]
    return [sum(1<<i for i,t in enumerate(cols) if (t&v).bit_count()%2)
            for v in range(4)]

def add(B,x):
    while x:
        p=x.bit_length()-1
        if p not in B:
            B[p]=x
            return True
        x^=B[p]
    return False

# All coefficients in this experiment are in units of 1/16.
def coef(u):
    return (0,3,0,-1,0,3)[u.bit_count()]

@lru_cache(None)
def chain(exclude,init):
    B={}
    if not all(add(B,x) for x in init): return None
    pts=sorted(((abs(coef(u)),u|t) for u in range(32) if coef(u) and u not in exclude
                for t in (0,32)),reverse=True)
    return tuple(w for w,x in pts if add(B,x))

@lru_cache(None)
def words(mask):
    return tuple(i for i in range(mask+1) if i&mask==i)

@lru_cache(None)
def odd(mask):
    return frozenset(i for i in words(mask) if i.bit_count()%2)

def span_extend(U,x):
    if x in U: return U
    return U|{u^x for u in U}

@lru_cache(None)
def inclusion(m,missing_top):
    if m<=1: return Q(1)
    if m%2: return Q(m-2,m) if missing_top else Q(1)
    return Q(m-missing_top-1,m-missing_top)

@lru_cache(None)
def safe(e,f):
    return e+f<=256 and (256-e-f)**2>=4*e*f

@lru_cache(None)
def certificate(nums,Ws):
    W=tuple(u for u in Ws if not any(u!=v and (u&v)==u for v in Ws))
    P=np.array([[(w>>i)&1 for i in range(len(nums))] for w in W],dtype=np.int64)
    def exact(cnt):
        m=list(map(int,cnt@P))
        return min(m)>0 and sum(Q(c*c,int(q)) for c,q in zip(nums,m))*int(cnt.sum())<=256
    cnt=np.ones(len(W),dtype=np.int64)
    a=np.array(nums,dtype=float)**2
    marg=cnt@P
    if exact(cnt): return True
    for it in range(320):
        idx=int(np.argmax(P@(a/marg**2)))
        cnt[idx]+=1
        marg+=P[idx]
        if it%8==0 and cnt.sum()*sum(a/marg)<256+1e-10 and exact(cnt):
            return True
    def objective(x):
        q=np.maximum(x@P,1e-12)
        return sum(a/q)/256,-(P@(a/q**2))/256
    sol=minimize(objective,cnt/cnt.sum(),jac=True,method='SLSQP',
                 bounds=[(0,1)]*len(W),constraints=[
                     dict(type='eq',fun=lambda x:x.sum()-1,jac=lambda x:np.ones_like(x))],
                 options={'ftol':1e-13,'maxiter':140})
    if np.isfinite(sol.x).all():
        for den in (8,12,16,24,32,48,64,96,120,240,1000,100000,100000000):
            c=np.rint(np.clip(sol.x,0,1)*den).astype(np.int64)
            if exact(c): return True
    return False

@lru_cache(None)
def geometry(labels,holes,U,V,sharednums,e,f):
    s,i,j=len(labels),len(U),len(V)
    m,l=s+i,s+j
    nums=sharednums+U+V
    k=len(nums)
    A=(1<<m)-1
    B=((1<<s)-1)|(((1<<j)-1)<<m)
    OA,OB=odd(A),odd(B)
    W0=OA|OB
    # Canonicalize possible located-hole tuples under permutations of
    # equal-numerator exclusive axes. Shared axes retain their identities.
    groups=tuple((0,h) for h in range(s))+tuple((1,c) for c in U)+tuple((2,c) for c in V)
    def key(loc):
        return (tuple(h is None for h in loc),
                tuple(sorted((g,tuple((h>>t)&1 if h is not None else 0 for h in loc))
                             for t,g in enumerate(groups))))
    def separate_ok(loc):
        ha=sum(h in OA and h.bit_count()==(m if m%2 else m-1) for h in loc)
        hb=sum(h in OB and h.bit_count()==(l if l%2 else l-1) for h in loc)
        return safe(e/inclusion(m,ha),f/inclusion(l,hb))

    def close(loc,excluded):
        # excluded[q] is the set in which an as-yet-unlocated hole q was
        # already tested and found not to lie. For a represented overlap
        # label, all its XOR relations must hold in both directions.
        rel={0:0}
        for z,h in list(zip(labels,[1<<t for t in range(s)]))+list(zip(holes,loc)):
            if h is None: continue
            if z in rel:
                if rel[z]!=h: return True
            else:
                if h in rel.values(): return True
                rel.update({v^z:w^h for v,w in rel.items()})
        loc=tuple(rel.get(z) for z in holes)
        if any(h is not None and (h in ex or h.bit_count()==1) for h,ex in zip(loc,excluded)):
            return True
        X,Y=set(words(A)),set(words(B))
        for h in rel.values():
            X=span_extend(X,h)
            Y=span_extend(Y,h)
        if len(X)>64 or len(Y)>64: return True
        W=frozenset(v for v in X|Y if v.bit_count()%2)
        for t,h in enumerate(loc):
            new=W-excluded[t]
            if h is None and new:
                seen=set()
                for v in (None,*sorted(x for x in new if x.bit_count()!=1 and x not in loc)):
                    loc1=loc[:t]+(v,)+loc[t+1:]
                    ky=key(loc1)
                    if ky in seen: continue
                    seen.add(ky)
                    exc1=excluded[:t]+((W if v is None else excluded[t]),)+excluded[t+1:]
                    if not close(loc1,exc1): return False
                return True
        W=tuple(sorted(W-set(loc)))
        ok=certificate(nums,W)
        if not ok and len(failures)<5:
            failures.append((labels,holes,nums,A,B,loc,W))
        return ok

    initial=(None,*sorted(x for x in W0 if x.bit_count()!=1))
    seen=set()
    for loc in product(initial,repeat=len(holes)):
        actual=[h for h in loc if h is not None]
        if len(set(actual))!=len(actual): continue
        if m==6 and not all(h in OA for h in loc): continue
        if l==6 and not all(h in OB for h in loc): continue
        if separate_ok(loc): continue
        ky=key(loc)
        if ky in seen: continue
        seen.add(ky)
        if not close(loc,tuple(W0 if h is None else frozenset() for h in loc)): return False
    return True

def analyze(a,b,pol):
    X,Y=embed(a),embed(b)
    zs=tuple(z for z in (1,2,3) if coef(X[z]) and coef(Y[z]))
    pts=[]
    holes=[]
    for z,t in product(zs,(0,1)):
        c=coef(X[z])
        d=coef(Y[z])*(-1)**(((pol&z).bit_count()+t)%2)
        label=8|(t<<2)|z
        if c+d:
            pts.append((label,X[z]|(t<<5),Y[z]|(t<<5),abs(c+d),
                        Q(abs(c*(c+d)),abs(c)+abs(d)),Q(abs(d*(c+d)),abs(c)+abs(d))))
        else: holes.append(label)
    if not holes: return 'unpunctured'
    assert len(holes)<=2
    rank=12-(3 if all(x.bit_count()%2==y.bit_count()%2 for x,y in zip(X,Y)) else 2)
    for s in range(len(pts)+1):
        for chosen in combinations(pts,s):
            U=chain(tuple(sorted(X[z] for z in zs)),tuple(p[1] for p in chosen))
            V=chain(tuple(sorted(Y[z] for z in zs)),tuple(p[2] for p in chosen))
            if U is None or V is None: continue
            labels=tuple(p[0] for p in chosen)
            nums=tuple(p[3] for p in chosen)
            e0=sum((p[4]**2 for p in chosen),Q(0))
            f0=sum((p[5]**2 for p in chosen),Q(0))
            for i in range(len(U)+1):
                for j in range(len(V)+1):
                    if not 1<=s+i+j<=min(rank,9): continue
                    m,l=s+i,s+j
                    e=e0+sum(c*c for c in U[:i])
                    f=f0+sum(c*c for c in V[:j])
                    im=inclusion(m,min(len(holes),1 if m%2 else m-2)) if m>=3 else inclusion(m,0)
                    il=inclusion(l,min(len(holes),1 if l%2 else l-2)) if l>=3 else inclusion(l,0)
                    if safe(e/im,f/il): continue
                    if not geometry(labels,tuple(holes),U[:i],V[:j],nums,e,f):
                        return 'unresolved'
    return 'all real weights excluded'

counts=Counter()
failures=[]
unresolved=[]
for a,b in product(shapes(),repeat=2):
    if not canonical(a,b): continue
    for pol in range(4):
        status=analyze(a,b,pol)
        counts[status]+=1
        if status=='unresolved': unresolved.append((a,b,pol))
print("Rank-two overlap, 5/5, all translations/bases:",dict(counts))
print("First surviving embeddings:",unresolved[:5])
print("First failed marginal certificates (overlap labels, holes, numerators /16, A, B, hole words, forced support):",failures[:3])
print("Distinct geometry and exact-mixture queries:",geometry.cache_info(),certificate.cache_info())
```
