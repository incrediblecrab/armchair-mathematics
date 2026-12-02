```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

x = sp.Symbol("x")

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def extend(U,v):
    if (U >> v) & 1:
        return U
    return U | sum(1 << (u^v) for u in bits(U))

@cache
def span(m):
    U = 1
    for v in bits(m):
        U = extend(U,v)
    return U

def dim(U):
    assert U > 0 and U.bit_count().bit_count() == 1
    return U.bit_count().bit_length()-1

def spaces(ground):
    layer = {1}
    for v in ground:
        layer |= {extend(U,v) for U in layer}
    return sorted(layer)

@cache
def gauss(n,k):
    if k==0 or k==n: return 1
    return gauss(n-1,k-1)+(1<<k)*gauss(n-1,k)

def sparse(rows):
    n = len(rows)
    Z = csr_matrix(([v for row in rows for v in row.values()],
                    [j for row in rows for j in row],
                    np.cumsum([0]+[len(row) for row in rows])),
                   shape=(n,n),dtype=np.int64)
    return Z,int(Z.sum(axis=1).max())

@cache
def left(a,p):
    c = 2+p
    states = [(K,j) for K in spaces(range(1,1<<c)) for j in range(a-p+1)]
    rows = [{h:gauss(a-p-j,k-j) << ((k-j)*(c-dim(L)))
             for h,(L,k) in enumerate(states) if k>=j and not K&~L}
            for K,j in states]
    return sparse(rows),states

@cache
def left_data(a,p,dead):
    Z,states = left(a,p)
    data = []
    for K,j in states:
        # If j>0 the surviving vectors outside C already span the entire lift.
        A = K if j else span(K & ~(15|dead))
        data.append((K&15,dim(K)+j,A&15,dim(A)+j))
    return np.array(data,dtype=np.int16).T

@cache
def right(b):
    labels = [0,1,2]+[1<<(i+2) for i in range(b)]
    all_edges = list(combinations(range(b+3),2))
    E = tuple(e for e in all_edges if e[1]>=3)
    v = tuple(labels[i]^labels[j] for i,j in E)
    states = spaces(labels[i]^labels[j] for i,j in all_edges)
    rows = [{j:1 for j,V in enumerate(states) if not U&~V} for U in states]
    return sparse(rows),states,E,v

@cache
def right_data(b,dead):
    _,states,E,v = right(b)
    live = sum(1<<w for i,w in enumerate(v) if not dead>>i&1)
    data = []
    for U in states:
        A = span(U&live)
        data.append((U&15,dim(U),A&15,dim(A)))
    return np.array(data,dtype=np.int16).T

def dot(Z,M):
    A,bound = Z
    assert M.min()>=0 and int(M.max())*bound < 2**63
    return A@M

tdim = np.array([i.bit_count().bit_length()-1 for i in range(16)])
def compute(a,b,p,dl,dr):
    L,_ = left(a,p)
    R,_,_,_ = right(b)
    lt,lr,ut,ur = left_data(a,p,dl)
    rt,rr,st,sr = right_data(b,dr)
    full = lr[:,None]+rr-tdim[lt,None]
    live = ur[:,None]+sr-tdim[ut[:,None]&st]
    ranks = np.where((lt[:,None]==rt)&(live==full),full,-1)
    nl,nr = ranks.shape
    r = int(ranks.max())
    groups = [np.where(ranks==s) for s in range(r+1)]
    wgt = L[0].getrow(0).toarray().ravel()[:,None]*R[0].getrow(0).toarray().ravel()
    f = tuple(int(wgt[g].sum()) for g in groups)
    assert f[0]==f[-1]==1 and f[1]==(1<<(a+2))-4+len(right(b)[2])-dl.bit_count()-dr.bit_count()
    h = np.zeros((nl,nr,r+1),dtype=np.int64)
    for s,g in enumerate(groups):
        h[g[0],g[1],r-s] = (-1)**(r-s)
    for t in range(r,-1,-1):
        g = groups[t]
        val = h[g]
        w = max(1,r-t)
        assert not val[:,w:].any() and np.array_equal(val[:,:w],val[:,w-1::-1])
        assert val.min()>=0
        if not t: break
        v = np.zeros((nl,nr,w),dtype=np.int64)
        v[g] = val[:,:w]
        v = dot(R,v.transpose(1,0,2).reshape(nr,-1)).reshape(nr,nl,w).transpose(1,0,2)
        v = dot(L,v.reshape(nl,-1)).reshape(nl,nr,w)
        for s in range(t):
            low = groups[s]
            d = t-s
            cur,add = h[low],v[low]
            assert int(np.abs(cur).max())+(d+1)*int(add.max()) < 2**63
            if d%2==0: add = -add
            for shift in range(d+1):
                cur[:,shift:shift+w] += add
            h[low] = cur
    return tuple(map(int,h[0,0,:r])),f

def action(b,pi,A1=4,A2=8):
    E = right(b)[2]
    base = [pi[0]^pi[1],pi[0]^pi[2],A1,A2]
    def image(v):
        w = 0
        for bit in bits(v): w ^= base[bit]
        return w
    lperm = [image(v)-4 for v in range(4,16)]
    rperm = [E.index(tuple(sorted((pi[i],pi[j])))) for i,j in E]
    def table(perm):
        out = [0]*(1<<len(perm))
        for m in range(1,len(out)):
            u = m&-m
            out[m] = out[m^u]|(1<<perm[u.bit_length()-1])
        return out
    return table(lperm),[v<<12 for v in table(rperm)]

def small_orbits(b,maxdel):
    n = 12+len(right(b)[2])
    ident = list(range(b+3))
    gens = [action(b,ident,8,4),action(b,ident,4,12),action(b,ident,5,8)]
    for i in [0,1]+list(range(3,b+2)):
        pi = ident.copy()
        pi[i],pi[i+1] = pi[i+1],pi[i]
        gens.append(action(b,pi))
    seen = set()
    for k in range(min(n,maxdel)+1):
        for S in combinations(range(n),k):
            m = sum(1<<i for i in S)
            if m in seen: continue
            seen.add(m)
            todo = [m]
            size = 0
            while todo:
                u = todo.pop()
                size += 1
                lo,hi = u&4095,u>>12
                for ltab,rtab in gens:
                    v = ltab[lo]|rtab[hi]
                    if v not in seen:
                        seen.add(v)
                        todo.append(v)
            yield (m&4095)<<4,m>>12,size

def inspect(h):
    P = sp.Poly.from_list(h[::-1],x,domain=sp.ZZ)
    Q = P
    while Q.eval(0)==0: Q = Q.exquo(sp.Poly(x,x))
    S = Q.sqf_part()
    # Isolate all positive roots of H(-x) over Q; use Sturm for any exception.
    roots = sp.Poly.from_list([v*(-1)**i for i,v in enumerate(h)][::-1],x).intervals(
        eps=sp.Rational(1,10**9))
    if len(roots)!=P.degree() or any(l<=0 or m!=1 for (l,u),m in roots):
        return None,(int(S.count_roots(-sp.oo,0)),S.degree())
    iv = [v for v,m in roots]
    ratio = (min(c/b for (a,b),(c,d) in zip(iv,iv[1:])),
             min(d/a for (a,b),(c,d) in zip(iv,iv[1:])))
    return ratio,None

def columns(a,b,dl,dr):
    labels = [0,1,2]+[1<<(2+a+i) for i in range(b)]
    return ([v for v in range(4,1<<(a+2)) if not dl>>v&1]
            +[labels[i]^labels[j] for k,(i,j) in enumerate(right(b)[2]) if not dr>>k&1])

def gamma(h):
    d = len(h)-1
    g = []
    for k in range(d//2+1):
        g.append(h[k]-sum(v*comb(d-2*i,k-i) for i,v in enumerate(g)))
    return tuple(g)

def run(a,b,maxdel):
    start = monotonic()
    E = right(b)[2]
    summaries = Counter()
    results = []
    roots_cache = {}
    seen_labelled = 0
    def test(dl,dr,size,p):
        nonlocal seen_labelled
        h,f = compute(a,b,p,dl,dr)
        if h not in roots_cache:
            roots_cache[h] = inspect(h)
        ratio,exception = roots_cache[h]
        desc = (tuple(bits(dl)),tuple(e for k,e in enumerate(E) if dr>>k&1))
        if exception:
            print("ROOT EXCEPTION",a,b,desc,"H ascending",h,"flat counts",f,
                  "distinct negative / sqf degree after stripping x",exception,
                  "surviving columns",columns(a,b,dl,dr),flush=True)
            if exception[0]<exception[1]: raise SystemExit
        seen_labelled += size
        summaries[len(h)] += size
        if ratio:
            right_full = int(max(right_data(b,dr)[3]))==b+2
            left_full = int(max(left_data(a,p,dl)[3]))==a+2
            results.append((ratio,desc,h,f,left_full and right_full,dl.bit_count()+dr.bit_count()))
    for dl,dr,size in small_orbits(b,maxdel):
        test(dl,dr,size,2)
    patterns = sum(comb(12+len(E),j) for j in range(min(maxdel,12+len(E))+1))
    assert seen_labelled==patterns
    reps = len(results)
    print("DEEP",a,b,"labelled patterns",patterns,"simple-negative representatives",reps,
          "labelled by surviving rank",dict(summaries),"distinct H",len(roots_cache),flush=True)
    if a>2:
        # This is the only further one-column deletion extending {4,8}
        # outside its T+<4,8> window, up to maps fixing that window pointwise.
        test((1<<4)|(1<<8)|(1<<16),0,1,3)
    for name,pool in [
            ("full rank", [q for q in results if len(q[2])==a+b+2]),
            ("both sides full and >=3 deletions", [q for q in results if q[4] and q[5]>=3]),
            ("both sides full and deletions on both sides",
             [q for q in results if q[4] and all(q[1]) and q[5]>=3])]:
        if not pool: continue
        z = min(pool,key=lambda q:q[0][1])
        other = [q for q in pool if q[2]!=z[2]]
        strict = all(z[0][1]<q[0][0] for q in other)
        print(name,"cases",len(pool),"closest deletion",z[1],
              "ratio bracket /10^6",(int(sp.floor(z[0][0]*10**6)),int(sp.ceiling(z[0][1]*10**6))),
              "strict vs other H",strict,"gamma",gamma(z[2]),flush=True)
    print("elapsed",round(monotonic()-start,2),flush=True)

# Whole starting matroid through four deletions. At the two rank-9 splits
# with the smallest preceding gaps, exhaust the entire chosen window:
# twelve projective columns in T+<4,8> and *all* graphic columns.
for args in [(2,3,4),(6,1,15),(5,2,19)]:
    run(*args)
```
