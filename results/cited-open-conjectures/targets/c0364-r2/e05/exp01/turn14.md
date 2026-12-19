```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
from math import comb, gcd
import time
import numpy as np
import sympy as sp

start = time.monotonic()
sites = [(i,j) for i in range(8) for j in range(8-i)]
ix = {a:i for i,a in enumerate(sites)}
inside = [i for i,(u,v) in enumerate(sites) if min(u,v,7-u-v)>0]
rh = []
for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for u,v in sites:
        Q = [(u+a,v+b),(u+c,v+d),(u,v),(u+a+c,v+b+d)]
        if all(z in ix for z in Q):
            rh.append([ix[z] for z in Q])
rh = np.array(rh)
def slack(h):
    return h[rh[:,0]]+h[rh[:,1]]-h[rh[:,2]]-h[rh[:,3]]
Af = slack(np.eye(len(sites),dtype=np.int64))
A = Af[:,inside]
edges = [[ix[k,0] for k in range(8)],[ix[7-k,k] for k in range(8)],
         [ix[0,k] for k in range(8)]]
pairs = {tuple(Af[i]+Af[j]):(i,j) for i,j in combinations(range(63),2)}
gap = []
for E in edges:
    for j in range(1,7):
        z = np.zeros(36,dtype=np.int64)
        z[E[j-1]],z[E[j]],z[E[j+1]] = -1,2,-1
        gap.append(pairs[tuple(z)])
gap = np.array(gap)
eqs = []
for p in inside:
    I = np.flatnonzero((rh[:,:2]==p).any(axis=1))
    other = np.where(rh[I,0]==p,rh[I,1],rh[I,0])
    dx = np.array([sites[j] for j in other])-sites[p]
    for v in (dx[:,0],dx[:,1],dx.sum(axis=1)):
        a,b = I[v>0],I[v<0]
        assert len(a)==len(b)==2 and np.array_equal(Af[a].sum(axis=0),Af[b].sum(axis=0))
        eqs.extend([tuple(a)+tuple(b),tuple(b)+tuple(a)])
eqs = np.array(eqs)
J,X,Y,Z = np.vstack((eqs[:,[0,2,3,1]],eqs[:,[1,2,3,0]])).T

def cost(m):
    q = [0]+[k for k in range(1,7) if m>>(k-1)&1]+[7]
    return sum(comb(j-i,2) for i,j in zip(q,q[1:]))
cs = [cost(i) for i in range(64)]
def dual(m):
    return int(f'{m:06b}'[::-1],2)
pats = {d:[] for d in range(2,16)}
for p in combinations_with_replacement(range(1,64),3):
    d = 15-sum(cs[m] for m in p)
    if d>=2 and p<=tuple(sorted(map(dual,p))):
        pats[d].append(p)

def forced_pattern(pat):
    # These equations hold even on Horn walls, by nonnegativity, not just
    # at a generic point of the face. The third edge reads in reverse.
    zero = [not (m>>j&1) for m in (pat[0],pat[1],dual(pat[2])) for j in range(6)]
    T = np.zeros(63,dtype=bool)
    T[gap[zero].ravel()] = True
    while True:
        n = T.sum()
        hit = T[eqs[:,0]] & T[eqs[:,1]]
        T[eqs[hit,2:].ravel()] = True
        if n==T.sum():
            return T

def lattice(T):
    E = sp.Matrix(A[T].tolist()) if T.any() else sp.zeros(0,15)
    N = sp.Matrix.hstack(*E.nullspace()) if E.rank()<15 else sp.zeros(15,0)
    if any(v.q!=1 for v in N):
        return None
    P = np.array(N,dtype=np.int64).reshape(15,N.cols)
    # Free-coordinate identity proves saturation of this lattice basis.
    free = [j for j in range(15) if j not in E.rref()[1]]
    assert np.array_equal(P[free],np.eye(len(free),dtype=int)) and not (A[T]@P).any()
    return P

@lru_cache(maxsize=12)
def plans(n,d):
    old = []
    for h in range(1,d+1):
        I = np.array(list(combinations(range(n-1,-1,-1),h)),dtype=np.int16)[::-1,::-1].copy()
        tabs = np.array([[comb(i,j) if i>=j else 0 for i in range(n)]
                         for j in range(h+1)],dtype=np.int64)
        sub = np.zeros((len(I),h),dtype=np.int32)
        for j in range(h):
            for u in range(h):
                if u!=j:
                    sub[:,j] += tabs[1+u-(u>j),I[:,u]]
        old.append((I,sub))
    return old

def minors(B):
    n,d = B.shape
    last = np.ones(1,dtype=np.int64)
    assert d<=8 and abs(B).max()<=6
    for h,(I,sub) in enumerate(plans(n,d),1):
        cur = np.zeros(len(I),dtype=np.int64)
        for j in range(h):
            cur += (-1)**(h-1+j)*B[I[:,j],h-1]*last[sub[:,j]]
        last = cur
    return I,last

def subgroup(G,t):
    g = np.unique(G.T%t,axis=0)
    v = np.zeros(len(G),dtype=np.int64)
    todo,seen = [v],{v.tobytes()}
    while todo:
        v = todo.pop()
        yield v
        for a in g:
            w = (v+a)%t
            if w.tobytes() not in seen:
                seen.add(w.tobytes())
                todo.append(w)

@lru_cache(maxsize=1000)
def denominators(key,d):
    N = np.frombuffer(key,dtype=np.int64).reshape(-1,d)
    I,dt = minors(N)
    rows = []
    # Anchor the fiber at ANY integer hive (only such fibers matter).
    # If M consists of d independent reduced tight rows, the reduced
    # vertex offset is in M^{-1} Z^d. Enumerate that finite group modulo
    # Z^d; the order, rather than det(M), is the actual denominator.
    for t0 in np.unique(abs(dt)):
        t = int(t0)
        if t<=2:
            continue
        M = N[I[abs(dt)==t]]
        adj = np.rint(t*np.linalg.inv(M)).astype(np.int64)
        assert np.array_equal(M@adj,t*np.broadcast_to(np.eye(d,dtype=int),M.shape))
        adj %= t
        cyclic = np.gcd(np.gcd.reduce(adj,axis=1),t)==1
        hit = cyclic.any(axis=1)
        if hit.any():
            u = adj[hit][np.arange(hit.sum()),:,cyclic[hit].argmax(axis=1)]
            for v in np.unique(u,axis=0):
                rows.extend((t,(k*v)%t) for k in range(1,t))
        for G in np.unique(adj[~hit],axis=0):
            rows.extend((t,v) for v in subgroup(G,t))
    out = set()
    for t,v in rows:
        g = gcd(t,int(np.gcd.reduce(v)))
        if t//g>2:
            out.add((t//g,tuple((v//g).tolist())))
    return tuple(sorted(out))

loc = {sites[j]:i for i,j in enumerate(inside)}
sym = []
for pm in permutations(range(3)):
    f = []
    for j in inside:
        a,b = sites[j]
        v = (a,b,7-a-b)
        f.append(loc[v[pm[0]],v[pm[1]]])
    sym.append(f)
sym = np.array(sym)
def canonical(r):
    return min(map(tuple,r[sym].tolist()))

def bits(b):
    return int.from_bytes(np.packbits(b,bitorder='little').tobytes(),'little')
@lru_cache(maxsize=20000)
def vertex(mask):
    ids = [j for j in range(63) if mask>>j&1]
    if len(ids)<15:
        return None
    p = 65537
    M = A[ids].T.copy()%p
    k,piv = 0,[]
    for j in range(len(ids)):
        nz = np.flatnonzero(M[k:,j])
        if not len(nz):
            continue
        i = k+int(nz[0])
        M[[k,i]] = M[[i,k]]
        v = M[k]*pow(int(M[k,j]),-1,p)%p
        M = (M-M[:,j,None]*v)%p
        M[k] = v
        piv.append(j)
        k += 1
        if k==15:
            break
    # Hadamard: every maximal minor is <=2^15, so modular rank is exact.
    if k<15:
        return None
    return tuple(ids[j] for i,j in enumerate(piv) if np.count_nonzero(M[i])==1)

def prop(lo,hi,s,t):
    INF = 10000
    lo,hi = lo.copy(),hi.copy()
    last = None
    while True:
        mask = bits(lo==0)
        if mask!=last:
            co = vertex(mask)
            if co is None:
                return None
            if co:
                hi[list(co)] = 0
            last = mask
        ll,hh = lo.copy(),hi.copy()
        np.maximum.at(ll,J,np.where(hi[Z]==INF,-INF,lo[X]+lo[Y]-hi[Z]))
        np.minimum.at(hh,J,np.where((hi[X]==INF)|(hi[Y]==INF),INF,hi[X]+hi[Y]-lo[Z]))
        ll += (s-ll)%t
        hh = np.where(hh==INF,INF,hh-(hh-s)%t)
        if (ll>hh).any():
            return None
        ll = np.minimum(ll,6*t+s)
        hh = np.where(hh>6*t+s,INF,hh)
        if np.array_equal(ll,lo) and np.array_equal(hh,hi):
            return ll,hh
        lo,hi = ll,hh

@lru_cache(None)
def rounding(t,r0):
    r = np.array(r0,dtype=np.int64)
    s = (A@r)%t
    state = prop(s,np.full(63,10000,dtype=np.int64),s,t)
    if state is None:
        return 'not_vertex'
    ids = np.flatnonzero(r)
    V = np.zeros((1<<len(ids),15),dtype=np.int16)
    V[:,ids] = -r[ids]+t*((np.arange(len(V))[:,None]>>np.arange(len(ids)))&1)
    Q = np.maximum(-(V@A.T),0).astype(np.int16)
    todo = [state]
    nodes = 0
    while todo:
        nodes += 1
        if nodes>80:
            return 'open'
        lo,hi = todo.pop()
        if ((Q<=lo).all(axis=1)).sum()>=4:
            continue
        possible = Q[(Q<=hi).all(axis=1)]
        if len(possible)<4:
            return 'open'
        miss = np.maximum(possible-lo,0)
        miss = miss[miss.any(axis=1)]
        m = miss[((miss>0).sum(axis=1)*100+miss.sum(axis=1)).argmin()]
        j = int(np.flatnonzero(m)[0])
        u = int(lo[j])+t*((int(m[j])+t-1)//t)
        assert lo[j]<u<=hi[j]
        l1,h1 = lo.copy(),hi.copy()
        l1[j],h1[j] = u,u-t
        for lb,ub in [(l1,hi),(lo,h1)]:
            nxt = prop(lb,ub,s,t)
            if nxt is not None:
                todo.append(nxt)
    return 'four_or_impossible'

globalstats = Counter()
open_examples = []
for d in (5,6,7,8):
    stats = Counter()
    seen = set()
    for i,pat in enumerate(pats[d]):
        if time.monotonic()-start>273:
            break
        T = forced_pattern(pat)
        P = lattice(T)
        if P is None or P.shape[1]>8:
            stats['lattice_or_dimension_limit'] += 1
            continue
        h = P.shape[1]
        if h<3:
            stats['smaller_forced_space'] += 1
            continue
        R = A@P
        R = R[R.any(axis=1)]
        N = np.unique(R*np.sign(R[np.arange(len(R)),(R!=0).argmax(axis=1)])[:,None],axis=0)
        if comb(len(N),h)>320000:
            stats['basis_budget'] += 1
            continue
        rr = denominators(N.tobytes(),h)
        fail = False
        for t,v in rr:
            r = canonical((P@v)%t)
            key = t,r
            result = rounding(t,r)
            if key not in seen:
                stats['distinct_order_'+str(t)] += 1
                stats[result] += 1
                seen.add(key)
            if result=='open':
                fail = True
                if len(open_examples)<8:
                    open_examples.append((d,pat,t,r))
        stats['open_patterns' if fail else 'closed_using_rounding' if rr else 'closed_exponent_at_most_two'] += 1
        if (i+1)%500==0:
            print('target',d,'index',i+1,'stats',dict(stats),'seconds',
                  round(time.monotonic()-start,1),flush=True)
    done = sum(stats[k] for k in ('lattice_or_dimension_limit','smaller_forced_space','basis_budget',
                                   'open_patterns','closed_using_rounding','closed_exponent_at_most_two'))
    globalstats.update(stats)
    print('target',d,'processed',done,'of',len(pats[d]),'next',pats[d][done:done+1],
          'stats',dict(stats),'first open residues',open_examples,'seconds',
          round(time.monotonic()-start,1),flush=True)
    if done<len(pats[d]):
        break
```
