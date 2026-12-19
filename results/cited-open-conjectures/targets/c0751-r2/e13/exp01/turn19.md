```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import numpy as np

# Remove the equal-spacing assumption at the ordinary (2,2) anchor.
# In either pencil the eight lights have six distinct heights: two
# heights carry pairs, four carry singletons. Each transverse slope
# must occur evenly (LL+2*LH+4*HH is even). Test this over the exact
# rational function field of the heights, and separately on the
# centrally symmetric height locus. No ordering of the six heights
# or noncollinearity of their projected light sites is assumed.
P = 998244353
free = (1,3,4,5,6,7)
E = [(i,j) for i,j in combinations(range(8),2) if (i,j) not in ((0,1),(2,3))]
assert len(E) == 26
ch = np.zeros((26,6), dtype=np.int64)
for e,(i,j) in enumerate(E):
    for k,f in enumerate(free):
        ch[e,k] = int(j==f)-int(i==f)

def simplex(n,d):
    if not n:
        yield ()
    else:
        for i in range(d+1):
            for v in simplex(n-1,d-i):
                yield (i,)+v

def grid(n):
    return np.array([tuple(x+10*(i+1) for i,x in enumerate(v))
                     for v in simplex(n,6)],dtype=np.int64).T

def inverse(x):
    return np.array([pow(int(t),-1,P) for t in x],dtype=np.int64)

@lru_cache(None)
def terms(n,k):
    src = {s:i for i,s in enumerate(combinations(range(n),k))}
    return tuple(tuple((src[J[:i]+J[i+1:]], j, (-1)**(k-i))
                       for i,j in enumerate(J))
                 for J in combinations(range(n),k+1))

# W is the exterior product of k independent constraint rows. W ^ r
# vanishes identically iff r is in their span. Keep all maximal minors,
# including values at grid points where the rank happens to drop.
def project(W, rows, k):
    n = rows.shape[1]
    out = np.empty((len(rows),len(terms(n,k)),rows.shape[2]),dtype=np.int64)
    for t,items in enumerate(terms(n,k)):
        value = sum(s * W[i] * rows[:,j,:] for i,j,s in items)
        out[:,t,:] = value % P
    return out

def labels(vs):
    seen = {}
    return tuple(seen.setdefault(v.tobytes(),i) for i,v in enumerate(vs))

def heights(mode,t,one):
    if mode == 'independent':
        a,b,c,d=t
        return [0*one,0*one,one,one,a,b,c,d]
    c,d=t
    return [-one,-one,one,one,c,-c,d,-d]

# Every possible matching over the function field has pinned rank <=5
# (the coordinate must separate both horizontal pairs). Specializing
# its polynomial rows at the indicated heights mod 11 therefore gives
# a nonzero pinned vector, even if some points collapse in that residue.
# Enumerate ALL such projective vectors; impose no separation mod 11.
def bucketings(z):
    dz=np.array([pow(int(z[j]-z[i]),-1,11) for i,j in E],dtype=np.int64)
    found=set()
    seen=passing=0
    for lead in range(6):
        n=5-lead
        for start in range(0,11**n,4096):
            t=np.arange(start,min(start+4096,11**n))
            v=np.zeros((len(t),6),dtype=np.int64)
            v[:,lead]=1
            for j in range(n):
                v[:,lead+1+j]=t%11
                t=t//11
            slopes=((v@ch.T)*dz)%11
            good=np.bitwise_xor.reduce(1<<slopes,axis=1)==0
            seen+=len(v)
            passing+=int(good.sum())
            for s in slopes[good]:
                found.add(tuple(sorted(tuple(map(int,np.flatnonzero(s==a)))
                                       for a in set(s))))
    assert seen==(11**6-1)//10
    return sorted(found),passing

# Each slope equality, after clearing denominators, has polynomial
# entries of total degree <=1 and coefficient l1 norm <=4. A k-minor
# has degree <=k and coefficient norm <=6!*4^6<P. The translated
# degree-six simplex is unisolvent over F_P (Newton interpolation).
# Thus testing all evaluation points is an exact characteristic-zero
# polynomial identity test, not a random specialization.
def light_test(mode):
    n=4 if mode=='independent' else 2
    g=grid(n)
    one=np.ones(g.shape[1],dtype=np.int64)
    z=heights(mode,g,one)
    R=np.zeros((28,6,len(one)),dtype=np.int64)
    for e,(i,j) in enumerate(E):
        R[e]=ch[e,:,None]*inverse(z[j]-z[i])
    R[26,0]=1
    R[27,1]=1
    R%=P
    z11=heights(mode,tuple(range(2,2+n)),1)
    buckets,passing=bucketings(z11)

    @lru_cache(maxsize=256)
    def basis(eq):
        if not eq:return one[None,:]
        e,f=eq[-1]
        return project(basis(eq[:-1]),(R[e]-R[f])[None,:,:],len(eq)-1)[0]

    @lru_cache(None)
    def audit(eq):
        W=basis(eq)
        assert np.any(W)
        v=project(W,R,len(eq))
        if not np.any(v[26]) or not np.any(v[27]):
            return None
        return labels(v[:26])

    stats=Counter()
    live=set()
    for b in buckets:
        def search(eq):
            stats['nodes']+=1
            ids=audit(eq)
            if ids is None:
                stats['forced horizontal collapse']+=1
                return
            least=None
            for block in b:
                odd={}
                for e in block:
                    sig=ids[e]
                    if sig in odd:del odd[sig]
                    else:odd[sig]=e
                if odd and (least is None or len(odd)<len(least)):
                    least=list(odd.values())
            if least is None:
                live.add((ids,6-len(eq)))
                return
            if len(eq)==5:
                stats['only zero pinned vector after further restriction']+=1
                return
            e=least[0]
            for f in least[1:]:
                search(tuple(sorted(eq+(tuple(sorted((e,f))),))))
        search(())
    print(mode,"six-height light test: mod-11 vectors passing / distinct buckets",
          passing,len(buckets),"exact search",dict(stats),
          "solution families by pinned nullity",dict(Counter(d for h,d in live)),flush=True)
    basis.cache_clear();audit.cache_clear()
    return live,z,one

generic,_,_=light_test('independent')
sym,z,one=light_test('symmetric')

# Expected symmetric families: the projected lights lie on two lines
# y=0 and y=z, each carrying two antipodal pairs. These normalizations
# use only a shear, a translation, and scaling of the transverse
# coordinate. Determine whether they actually EXHAUST the generic
# symmetric test rather than assuming this from the arithmetic example.
explicit=set()
for a,b in product(range(2),repeat=2):
    y=[a*z[0],(1-a)*z[1],b*z[2],(1-b)*z[3],
       0*one,0*one,z[6],z[7]]
    v=np.stack([((y[j]-y[i])*inverse(z[j]-z[i]))%P for i,j in E])
    h=labels(v)
    assert all(t%2==0 for t in Counter(h).values())
    explicit.add((h,1))
print("Symmetric light families exactly the two-line realizations:",sym==explicit,
      "number of labeled explicit families",len(explicit),flush=True)

# If exhaustive, glue the two symmetric pencils. Use heights
# +/-a for the a-pairs, +/-b for the b-pairs, +/-1 and +/-d for
# the singletons, where a,b,d are algebraically independent.
# Normalize BOTH horizontal coordinates to vanish at the +/-1
# singletons and to equal z at the +/-d singletons. At a-levels,
# x is {0,z} and y is free; at b-levels the roles are reversed.
# The two endpoint orders in each pair are immaterial in the full set.
if sym==explicit:
    g=grid(3)
    a,b,d=g
    one=np.ones(len(a),dtype=np.int64)
    zero=0*one
    z=[a,a,-a,-a,b,b,-b,-b,one,-one,d,-d]
    lev=[0,0,1,1,2,2,3,3,4,5,6,7]
    T=[(i,j) for i,j in combinations(range(12),2) if lev[i]!=lev[j]]
    mask=[(1<<i)|(1<<j) for i,j in T]
    assert len(T)==62
    const=lambda c:np.stack((c,zero,zero))
    v0,v1=np.stack((zero,one,zero)),np.stack((zero,zero,one))
    X=[const(zero),const(a),const(zero),const(-a),v0,v0,v1,v1,
       const(zero),const(zero),const(d),const(-d)]
    Y=[v0,v0,v1,v1,const(zero),const(b),const(zero),const(-b),
       const(zero),const(zero),const(d),const(-d)]
    # Three homogeneous coefficients per coordinate: (1,u,v).
    # In a difference of two slopes, cleared constant entries have
    # degree <=2, all others <=1. Their coefficient l1 norms are
    # <=8. All minors here have degree <=6, coefficient norm
    # <=3!*8^3<P, so the same exact grid identity test applies.
    def make(F):
        return np.stack([((F[j]-F[i])*inverse(z[j]-z[i]))%P for i,j in T]+[const(one)])
    forms=[make(X),make(Y)]
    @lru_cache(maxsize=512)
    def bas(side,eq):
        if not eq:return one[None,:]
        e,f=eq[-1]
        R=forms[side]
        return project(bas(side,eq[:-1]),(R[e]-R[f])[None,:,:],len(eq)-1)[0]
    @lru_cache(None)
    def info(side,eq):
        W=bas(side,eq)
        v=project(W,forms[side],len(eq))
        if not np.any(v[-1]):return None
        lin=labels(project(v[-1],forms[side][:-1],len(eq)+1)) if len(eq)<2 else (0,)*62
        return labels(v[:-1]),lin
    st=Counter()
    seen=set()
    def glue(A,B):
        if (A,B) in seen:return
        seen.add((A,B));st['nodes']+=1
        x,y=info(0,A),info(1,B)
        if x is None or y is None:
            st['inconsistent affine constraint']+=1
            return
        classes={}
        for i,key in enumerate(zip(x[0],y[0])):
            classes.setdefault(key,[]).append(i)
        if any(len(v)>2 or (len(v)==2 and mask[v[0]]&mask[v[1]]) for v in classes.values()):
            st['forced triple or incident mates']+=1
            return
        singles=[v[0] for v in classes.values() if len(v)==1]
        if not singles:
            st['complete transverse matching']+=1
            print("Unresolved generic spatial stratum; matching equations in x,y",A,B,flush=True)
            return
        best=None
        for e in singles:
            opts=[f for f in singles if not mask[e]&mask[f]
                  and all(v[0][e]==v[0][f] or v[1][e]!=v[1][f] for v in (x,y))]
            if not opts:
                st['edge without feasible mate']+=1
                return
            if best is None or len(opts)<len(best[1]):best=(e,opts)
        e,opts=best
        for f in opts:
            h=tuple(sorted((e,f)))
            glue(A if x[0][e]==x[0][f] else tuple(sorted(A+(h,))),
                 B if y[0][e]==y[0][f] else tuple(sorted(B+(h,))))
    glue((),())
    print("Generic symmetric eight-height joint pencil test:",dict(st),flush=True)
print("These function-field tests do not discard exceptional algebraic height loci.")
```
