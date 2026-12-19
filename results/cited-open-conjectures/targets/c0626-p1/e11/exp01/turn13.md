```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Turn 11 forces a direction with an affine fiber of size <=1 for
# EVERY remaining core coloring marginal. Split along that direction.
# After discarding the sparse fiber, a 15-selection from the other two
# fibers must take multiples of three from both. If the sparse term
# exists, complementation covers selections using it. In this experiment
# examine the two fibers jointly, along all 364 normal directions of
# their common F3^6. Their colorings have independent translation gauges
# but only a SIMULTANEOUS conjugation gauge.
start=monotonic()
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def comps(n):
    return [(n-i-j,i,j) for i in range(n+1) for j in range(n-i+1)]
def rot(v):
    return v[1:]+v[:1]
def canon(p,w):
    return min((p,w),(rot(p),rot(w)),(rot(rot(p)),rot(rot(w))))
def rev(p):
    return (p[0],p[2],p[1])
rank5=(16,16,16,16,15,13,10,8)
rank6=(16,16,16,16,16,16,15,12)

@lru_cache(None)
def local(n,d,fine):
    # Also enforce the previously certified rank-five bounds separately
    # in each affine fiber inside this rank-six slice.
    H=set()
    for p in comps(d):
        for w in comps(n-2*d):
            if any(b>rank5[a] for a,b in zip(p,w)): continue
            if fine: H.add(canon(p,w))
            else: H.add(canon((0,0,0),tuple(2*a+b for a,b in zip(p,w))))
    return tuple(sorted(H))

@lru_cache(None)
def single(w):
    M=[(1,0,0)]
    for t,b in enumerate(w):
        for _ in range(b):
            M.append((0,0,0))
            for j in range(len(M)-1,0,-1):
                M[j]=tuple(M[j][u]+M[j-1][(u-t)%3] for u in range(3))
    return M

@lru_cache(None)
def double(p):
    M={(0,0):(1,0,0)}
    for t,b in enumerate(p):
        for _ in range(b):
            N={}
            for (i,j),v in M.items():
                for h,k,z in ((i,j,0),(i+1,j,t),(i,j+1,2*t)):
                    w=N.setdefault((h,k),[0,0,0])
                    for u in range(3): w[(u+z)%3]+=v[u]
            M=N
    return M

@lru_cache(None)
def profiles(n,d,fine,l):
    if not fine: return ((0,0,l),) if 0<=l<=n else ()
    return tuple((i,j,l-i-2*j) for i in range(d+1) for j in range(d+1-i)
                 if 0<=l-i-2*j<=n-2*d)

@lru_cache(12000)
def fourier(n,d,fine,prof):
    i,j,k=prof
    out=[]
    for p,w in local(n,d,fine):
        a,b=double(p)[i,j],single(w)[k]
        v=[sum(a[t]*b[(u-t)%3] for t in range(3)) for u in range(3)]
        # Eisenstein integer A+B*omega.
        out.append((v[0]-v[2],v[1]-v[2]))
    return np.array(out,np.int64).T

def screen(e,n,d,m,h,fa,fb,maxcells=3800000):
    a=local(n,d,fa); b=local(m,h,fb)
    if not a or not b: return "excluded: no local type",0
    ia={v:i for i,v in enumerate(a)}; ib={v:i for i,v in enumerate(b)}
    ja=np.array([ia[canon(rev(p),rev(w))] for p,w in a])
    jb=np.array([ib[canon(rev(p),rev(w))] for p,w in b])
    x,y=np.indices((len(a),len(b)),dtype=np.int32).reshape(2,-1)
    keep=(x*len(b)+y<=ja[x]*len(b)+jb[y])
    # With no third term, the two class sums must cancel for every
    # direction; cyclic relabeling of a 0 mod 3 sized fiber preserves it.
    if not e:
        def checksum(rows):
            return np.array([sum(t*(2*p[t]+w[t]) for t in range(3))%3 for p,w in rows])
        keep&=(checksum(a)[x]+checksum(b)[y])%3==0
    x=x[keep]; y=y[keep]
    if not len(x): return "excluded: no joint type",0
    pairs=[]
    for l in (3,15):
        for z in range(0,l+1,3):
            pairs.extend((p,q) for p in profiles(n,d,fa,z) for q in profiles(m,h,fb,l-z))
    if len(x)*(len(pairs)+16)>maxcells: return "size limit",len(x)
    rows=[]; rhs=[]
    def add(v,t):
        rows.append(np.broadcast_to(v,len(x)).astype(np.int64)); rhs.append(t)
    dirs=364
    add(1,dirs)
    for (N,D,hh,f,ids) in ((n,d,a,fa,x),(m,h,b,fb,y)):
        for t in (2,3):
            if f:
                for i in range(t+1):
                    j=t-i
                    if i>D or j>N-2*D: continue
                    v=np.array([sum(C(u,i)*C(z,j) for u,z in zip(p,w)) for p,w in hh])
                    add(v[ids],C(D,i)*C(N-2*D,j)*(3**(7-t)-1)//2)
            else:
                rep=D if t==2 else D*(N-2)
                if N<t: continue
                v=np.array([sum(C(z,t) for z in w) for p,w in hh])
                add(v[ids],(C(N,t)-rep)*(3**(7-t)-1)//2+
                    rep*(3**(8-t)-1)//2)
    for p,q in pairs:
        ax,bx=fourier(n,d,fa,p)[:,x]
        ay,by=fourier(m,h,fb,q)[:,y]
        # Trace of the product, not the product of the traces.
        def ways(N,D,f,P):
            i,j,k=P
            return C(D,i)*C(D-i,j)*C(N-2*D,k) if f else C(N,k)
        add((2*ax-bx)*ay-(ax+bx)*by,-ways(n,d,fa,p)*ways(m,h,fb,q))
    A=np.array(rows,np.int64); B=np.array(rhs,np.int64)
    scale=np.maximum(1,np.maximum(np.max(abs(A),axis=1),abs(B)))
    mat=A/scale[:,None]; v=B/scale
    # Solve the small-variable dual directly. Its objective is always
    # <=0, with a strictly negative value sufficient for exclusion.
    lp=linprog(v,A_ub=-mat.T,b_ub=np.zeros(len(x)),bounds=(-1,1),
               method="highs",options={"time_limit":5.0})
    if not lp.success: return "solver limit",len(x)
    if lp.fun>=-1e-8: return "open relaxation",len(x)
    den=10**11
    z=np.rint(lp.x*(den/scale)).astype(np.int64)
    assert int(max(abs(z)*scale))*len(z)*dirs<2**62
    gap=int(z@B)-dirs*int(np.min(z@A))
    if gap>=0: return "uncertified",len(x)
    return "exact exclusion",gap

cases=[]
for e in (0,1):
    for n in range(e,(30-e)//2+1):
        m=30-e-n
        if n%3!=e or m%3!=e: continue
        for d in range(8):
            h=7-d
            if 0<=n-2*d<=rank6[d] and 0<=m-2*h<=rank6[h]:
                cases.append((e,n,d,m,h))
print("sparse-fiber possibilities (small fiber size, main fiber sizes, doubles allocated):",
      len(cases),flush=True)
rows=cases
for mode in ("coarse","refine short","refine long","both"):
    counts=Counter(); nxt=[]; first=None
    for j,key in enumerate(rows):
        if monotonic()-start>252:
            counts["not run"]+=len(rows)-j; nxt.extend(rows[j:]); break
        fa=mode in ("refine short","both")
        fb=mode in ("refine long","both")
        status,w=screen(*key,fa,fb)
        counts[status]+=1
        if status=="exact exclusion" or status.startswith("excluded:"):
            if first is None: first=(key,w)
        else: nxt.append(key)
    print(mode,dict(counts),"first exclusion and exact gap if applicable",first,
          "elapsed",round(monotonic()-start,1),flush=True)
    rows=nxt
    if monotonic()-start>252: break
print("unexcluded allocations (e,n,d,m,h):",rows,flush=True)
```
