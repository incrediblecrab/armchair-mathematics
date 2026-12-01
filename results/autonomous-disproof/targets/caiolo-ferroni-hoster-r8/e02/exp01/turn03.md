```python
from itertools import combinations
from functools import cache
from collections import Counter
from math import comb
import time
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

def span(m):
    U = 1
    for v in bits(m):
        U = extend(U,v)
    return U

def dim(U):
    return U.bit_count().bit_length()-1

@cache
def spaces(n):
    rows = {1}
    for v in range(1,1<<n):
        rows |= {extend(U,v) for U in rows}
    return sorted(rows)

@cache
def gauss(n,k):
    if k < 0 or k > n: return 0
    if k == 0 or k == n: return 1
    return gauss(n-1,k-1) + (1<<k)*gauss(n-1,k)

def sparse(rows):
    n = len(rows)
    indices = [j for row in rows for j in row]
    values = [v for row in rows for v in row.values()]
    ptr = np.cumsum([0]+[len(row) for row in rows])
    Z = csr_matrix((np.array(values,dtype=np.int64),indices,ptr),shape=(n,n))
    return Z,int(Z.sum(axis=1).max())

@cache
def left(a,deleted):
    p = max([0]+[v.bit_length()-2 for v in deleted])
    c = p+2
    assert p <= a
    states = [(K,j) for K in spaces(c) for j in range(a-p+1)]
    dead = 15 | sum(1<<v for v in deleted)
    data,rows = [],[]
    for K,j in states:
        A = K if j else span(K & ~dead)
        data.append((K&15,dim(K)+j,A&15,dim(A)+j))
        rows.append({h:gauss(a-p-j,k-j) << ((k-j)*(c-dim(L)))
                     for h,(L,k) in enumerate(states) if not K&~L and k>=j})
    return sparse(rows),data,states.index((1,0))

@cache
def parts(n):
    if not n: return [()]
    bit = 1<<(n-1)
    out = []
    for P in parts(n-1):
        out.append(P+(bit,))
        for i,s in enumerate(P):
            out.append(P[:i]+(s|bit,)+P[i+1:])
    return out

@cache
def right_zeta(b,q):
    n = b+3
    fixed = (1<<(3+q))-1
    ids,reps,lookup = {},[],{}
    for P in parts(n):
        typ = tuple(sorted(((m&fixed)<<4)+(m&~fixed).bit_count() for m in P))
        if typ not in ids:
            ids[typ] = len(reps)
            reps.append(P)
        lookup[P] = ids[typ]
    rows = []
    for P in reps:
        un = [0]*(1<<len(P))
        for m in range(1,len(un)):
            u = m&-m
            un[m] = un[m^u]|P[u.bit_length()-1]
        rows.append(Counter(lookup[tuple(un[m] for m in g)] for g in parts(len(P))))
    return sparse(rows),reps,lookup[tuple(1<<i for i in range(n))]

def trace(P):
    t = 1
    for m in P:
        for pair,flag in ((3,2),(5,4),(6,8)):
            if m&pair == pair: t |= flag
    return t

@cache
def right(b,edges):
    endpoints = sorted({v for e in edges for v in e if v>=3})
    rename = {v:3+i for i,v in enumerate(endpoints)}
    dead = {tuple(sorted(rename.get(v,v) for v in e)) for e in edges}
    dead.update([(0,1),(0,2),(1,2)])
    n = b+3
    Z,reps,bot = right_zeta(b,len(endpoints))
    adj = [sum(1<<v for v in range(n) if v!=u and tuple(sorted((u,v))) not in dead)
           for u in range(n)]
    comps = [()]*(1<<n)
    for m in range(1,1<<n):
        seen = todo = m&-m
        while todo:
            u = todo&-todo
            new = adj[u.bit_length()-1]&m&~seen
            todo = (todo^u)|new
            seen |= new
        comps[m] = (seen,)+comps[m^seen]
    data = []
    for P in reps:
        Q = tuple(t for s in P for t in comps[s])
        data.append((trace(P),n-len(P),trace(Q),n-len(Q)))
    return Z,data,bot

def dot(Z,M):
    A,bound = Z
    assert M.min()>=0 and bound*int(M.max()) < 2**63
    return A@M

def compute(a,b,deleted,edges):
    L,ld,lb = left(a,deleted)
    R,rd,rb = right(b,edges)
    nl,nr = len(ld),len(rd)
    rt,rr,st,sr = np.array(rd).T
    tdim = np.array([dim(i) for i in range(16)])
    ranks = np.full((nl,nr),-1,dtype=np.int8)
    for i,(lt,lr,ut,ur) in enumerate(ld):
        full = lr+rr-dim(lt)
        # Each restricted flat has a unique lift spanned by its survivors.
        ok = (rt==lt)&(ur+sr-tdim[ut&st]==full)
        ranks[i,ok] = full[ok]
    r = int(ranks.max())
    groups = [np.where(ranks==s) for s in range(r+1)]
    weights = L[0].getrow(lb).toarray().ravel()[:,None]*R[0].getrow(rb).toarray().ravel()
    f = tuple(int(weights[g].sum()) for g in groups)
    assert f[0]==f[-1]==1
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
            d = t-s
            low = groups[s]
            add,cur = v[low],h[low]
            assert int(np.abs(cur).max())+(d+1)*int(add.max()) < 2**63
            if not d%2: add = -add
            for shift in range(d+1):
                cur[:,shift:shift+w] += add
            h[low] = cur
    return tuple(map(int,h[lb,rb,:r])),f

def cases(a,b):
    ed = [e for e in combinations(range(b+3),2) if e[1]>=3]
    yield (),()
    yield (4,),()
    yield (4,5),()
    if a>=2: yield (4,8),()
    for k in (1,2):
        seen = set()
        for es in combinations(ed,k):
            shape = tuple(sorted(sum(v<3 for v in e) for e in es))
            common = set(es[0])&set(es[1]) if k==2 else set()
            key = shape,tuple(v<3 for v in common)
            if key not in seen:
                seen.add(key)
                yield (),es
                if k==1: yield (4,),es

def gamma(h):
    d = len(h)-1
    g = []
    for k in range(d//2+1):
        g.append(h[k]-sum(v*comb(d-2*i,k-i) for i,v in enumerate(g)))
    return tuple(g)

def check(h):
    P = sp.Poly.from_list(h[::-1],x,domain=sp.ZZ)
    while P.eval(0)==0: P = P.exquo(sp.Poly(x,x))
    S = P.sqf_part()
    return int(S.count_roots(-sp.oo,0)),S.degree()

def isolate(h):
    P = sp.Poly.from_list([v*(-1)**i for i,v in enumerate(h)][::-1],x,domain=sp.ZZ)
    roots = P.intervals(eps=sp.Rational(1,10**9))
    assert len(roots)==len(h)-1 and all(m==1 and l>0 for (l,u),m in roots)
    iv = [v for v,m in roots]
    return (min(c/b for (a,b),(c,d) in zip(iv,iv[1:])),
            min(d/a for (a,b),(c,d) in zip(iv,iv[1:]))),iv

def bracket(ratio):
    l,u = ratio
    return int(sp.floor(l*10**6)),int(sp.ceiling(u*10**6))

configs = [(2,3)]+[(a,r-2-a) for r in (7,8,9) for a in range(1,r-2) if (a,r-2-a)!=(2,3)]
allrows = []
for a,b in configs:
    t0 = time.monotonic()
    rows = []
    n = (1<<(a+2))-4+comb(b+3,2)-3
    for dl,dr in cases(a,b):
        h,f = compute(a,b,dl,dr)
        assert f[1]==n-len(dl)-len(dr)
        sturm = check(h)
        if sturm[0] != sturm[1]:
            print("CANDIDATE",a,b,dl,dr,h,f,sturm,flush=True)
            raise SystemExit
        if sturm[1]!=len(h)-1 or not h[0]:
            print("MULTIPLICITY OR ZERO",a,b,dl,dr,h,f,sturm,flush=True)
            raise SystemExit
        ratio,iv = isolate(h)
        rows.append((ratio,(a,b,dl,dr),h,f,iv))
    best = min(rows,key=lambda z:z[0][1])
    strict = all(best[0][1]<q[0][0] for q in rows if q is not best)
    print("SPLIT",a,b,"n",n,"representatives",len(rows),"labelled",1+n+comb(n,2),
          "distinct H",len({q[2] for q in rows}),"simple negative roots",len(h)-1,
          "closest deletion",best[1][2:],"certified strict optimum",strict,
          "ratio bracket /10^6",bracket(best[0]),"seconds",round(time.monotonic()-t0,2),flush=True)
    allrows.extend(rows)
    left.cache_clear()
    right.cache_clear()
    right_zeta.cache_clear()

for r in (7,8,9):
    sub = [q for q in allrows if len(q[2])==r]
    for group in (sub,[q for q in sub if len(q[1][2])+len(q[1][3])==2]):
        best = min(group,key=lambda z:z[0][1])
        print("RANK",r,"out of",len(group),"closest",best[1],"bracket /10^6",bracket(best[0]),
              "gamma ascending",gamma(best[2]),"flat counts",best[3],
              "strict",all(best[0][1]<q[0][0] for q in group if q is not best),flush=True)
    # Try a common sign certificate: one rational strictly between each
    # pair of consecutive root bands of H(-x), across the entire rank.
    sep = []
    for i in range(r-2):
        lo = max(q[4][i][1] for q in sub)
        hi = min(q[4][i+1][0] for q in sub)
        if lo>=hi: break
        den = 1
        while (sp.floor(lo*den)+1)/den>=hi: den*=2
        sep.append(sp.Rational(sp.floor(lo*den)+1,den))
    if len(sep)==r-2:
        margins = [min((-1)**i*sum(c*(-s.p)**j*s.q**(r-1-j) for j,c in enumerate(q[2]))
                       for q in sub) for i,s in enumerate(sep,1)]
        assert min(margins)>0
        print("COMMON H(-x) separators",r,sep,"minimum signed denominator-cleared values",margins)
print("TOTAL",len(allrows),"distinct H",len({q[2] for q in allrows}),flush=True)
```
