```python
from itertools import combinations, combinations_with_replacement, permutations
from fractions import Fraction as Fr
from math import comb
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import sympy as sp

edges = list(combinations(range(4), 2))
def graph_closure(mask):
    p = list(range(4))
    def root(i):
        while p[i] != i:
            i = p[i]
        return i
    for i, (a,b) in enumerate(edges):
        if mask >> i & 1:
            p[root(a)] = root(b)
    return (sum(1 << i for i,(a,b) in enumerate(edges) if root(a)==root(b)),
            4-len({root(a) for a in range(4)}))

gr = [graph_closure(i) for i in range(64)]
graph_flats = [i for i in range(64) if gr[i][0]==i]
def perm_masks(bitperm):
    return [sum(1 << v for j,v in enumerate(bitperm) if i>>j & 1)
            for i in range(1 << len(bitperm))]
graph_perms = [perm_masks([edges.index(tuple(sorted((p[a],p[b])))) for a,b in edges])
               for p in permutations(range(4))]
bool_perms = [perm_masks(p) for p in permutations(range(3))]
def factor(F, boolean=False):
    ranks = list(map(int.bit_count,range(8))) if boolean else [r for _,r in gr]
    flats = range(8) if boolean else graph_flats
    group = [p for p in (bool_perms if boolean else graph_perms) if p[F]==F]
    orbits = sorted({tuple(sorted({p[v] for p in group})) for v in flats},
                    key=lambda o:(ranks[o[0]],o[0]))
    reps = [o[0] for o in orbits]
    L = np.array([[sum((u & v)==u for u in o) for o in orbits] for v in reps],
                 dtype=np.int64)
    return (np.array([ranks[v] for v in reps]), np.array([ranks[v|F]-ranks[v] for v in reps]),
            np.array(list(map(len,orbits))), L, reps)

kinds = [0,1,11,33,63]  # empty, edge 01, triangle 012, matching 01|23, full
kf = [factor(f) for f in kinds]
bf = [factor((1<<c)-1,True) for c in range(4)]
q = [[(-1)**i * comb(e-i,i) for i in range(e//2+1)] for e in range(9)]
def addprod(dst,src,poly,sgn):
    for i,v in enumerate(poly):
        if i:
            dst[...,i:] += (sgn*v)*src[...,:-i]
        else:
            dst += (sgn*v)*src

def calculate(key):
    *ks,c = key
    factors = [kf[i] for i in ks]+[bf[c]]
    shape = tuple(len(f[0]) for f in factors)
    axes = np.indices(shape).reshape(4,-1)
    n = axes.shape[1]
    rank = sum(f[0][u] for f,u in zip(factors,axes))
    deficit = sum(f[1][u] for f,u in zip(factors,axes))
    mult = np.prod([f[2][u] for f,u in zip(factors,axes)],axis=0)
    assert sum(mult)==27000
    rk = rank-(deficit==0)
    valid = deficit!=1
    def zeta(a):
        v = a.reshape(shape+(5,))
        for i,f in enumerate(factors):
            assert np.max(np.abs(v)) < 2**59
            v = np.moveaxis(np.tensordot(f[3],v,axes=(1,i)),0,i)
        return v.reshape(n,5)
    def weighted(a):
        return mult.astype(object) @ a.astype(object)
    # F_j=(A^{-1})_{0,j}, evaluated in the symmetric gamma basis of degree j.
    # Z[j] sums its rank-j values over the downset of each product flat.
    Z = [np.zeros((n,5),dtype=np.int64)]
    Z[0][:,0] = 1
    sums = [np.array([1,0,0,0,0],dtype=object)]
    for k in range(1,9):
        v = np.zeros((n,5),dtype=np.int64)
        for j in range(k):
            assert np.max(np.abs(Z[j])) < 10**13
            addprod(v,Z[j],q[k-j],-(-1)**(k-j))
        if k<8:
            v[~(valid & (rk==k))] = 0
            assert not np.any(v[:,k//2+1:])
            sums.append(weighted(v))
            Z.append(zeta(v))
    I = np.flatnonzero(valid & (rk==8))
    J = np.flatnonzero(valid & (rk>=9) & (rk<11))
    # v[J] treats each potential new hyperplane as rank eight, not its old Q-rank.
    N = np.ones((len(J),len(I)),dtype=np.int64)
    for u,f in zip(axes,factors):
        N *= f[3][np.ix_(u[J],u[I])]
    assert np.all(N.sum(axis=1)>0)
    delta = v[J].astype(object) - N.astype(object) @ v[I].astype(object)
    sums.append(mult[I].astype(object) @ v[I].astype(object))
    base = np.zeros(5,dtype=object)
    for j in range(9):
        addprod(base,sums[j],q[8-j],(-1)**(10-j))
    assert min(base)>0
    reps = [tuple(f[4][u[j]] for f,u in zip(factors,axes)) for j in J]
    return dict(key=key, base=base, delta=delta, N=N, m=mult[I], reps=reps,
                n8=int(sum(mult[I])), nh=int(sum(mult[J])))

keys = [ks+(c,) for ks in combinations_with_replacement(range(5),3) for c in range(4)
        if 4<=sum(gr[kinds[k]][1] for k in ks)+c<=7]
data = [calculate(key) for key in keys]
print("F types by rank:",sorted(Counter(sum(gr[kinds[k]][1] for k in key[:3])+key[3]
                                       for key in keys).items()))
print("labeled rank-8 flat and candidate-H ranges:",
      [(min(d[k] for d in data),max(d[k] for d in data)) for k in ('n8','nh')])

def weights(t):
    if t is None:  # leading coefficient
        return np.array([0,0,0,0,1],dtype=object)
    a,b=t.numerator,t.denominator
    return np.array([a**i*b**(4-i) for i in range(5)],dtype=object)

calls = Counter()
cache = {}
def bound(d,t,s):
    key = (d['key'],t,s)
    if key in cache:
        return cache[key]
    w=weights(t)
    B=int(s*(d['base'] @ w))
    gains=-s*(d['delta'] @ w)
    keep=gains>0
    A=d['N'][keep]
    g=[int(z) for z in gains[keep]]
    m=list(map(int,d['m']))
    D=65536
    def finish(v,method):
        cache[key]=v
        calls[method]+=1
        return v
    if B<=0 or not g:
        return finish(Fr(B),'baseline')
    # A[h,i] counts labeled rank-8 flats of type i in a single H of type h.
    # Integer face prices Y satisfying A Y >= D*g bound every packing.
    sizes=A.sum(axis=1).tolist()
    prices=[0]*len(m)
    for row,gh,nh in zip(A,g,sizes):
        p=(D*gh+nh-1)//nh
        for i in np.flatnonzero(row):
            prices[i]=max(prices[i],p)
    slack=D*B-sum(a*b for a,b in zip(m,prices))
    if slack>0:
        return finish(Fr(slack,D),'uniform prices')
    scale=max(g)
    lp=linprog(m,A_ub=-csr_matrix(A,dtype=float),b_ub=-np.array([z/scale for z in g]),
               bounds=(0,None),method='highs')
    if not lp.success:
        return finish(None,'no LP prices')
    Y=[max(0,round(float(z)*scale*D)) for z in lp.x]
    AY=A.astype(object) @ np.array(Y,dtype=object)
    bump=max([0]+[(D*z-int(a)+h-1)//h for z,a,h in zip(g,AY,sizes)])
    Y=[y+bump for y in Y]
    assert all(int(a)+bump*h>=D*z for z,a,h in zip(g,AY,sizes))
    return finish(Fr(D*B-sum(a*b for a,b in zip(m,Y)),D),'verified LP prices')

grid=sorted({Fr(k,4)*Fr(2)**j for j in range(-14,6) for k in range(4,8)})
for d in data:
    intervals={i:{} for i in (1,2,3)}
    last=1
    changes=0
    for u in grid:
        w=weights(-u)
        v=int(d['base'] @ w)
        if not v: continue
        sign=1 if v>0 else -1
        if sign!=last:
            changes+=1
            last=sign
        if changes in intervals:
            intervals[changes][-u]=Fr(abs(v),int(d['base'] @ abs(w)))
    d['intervals']=intervals

def proved(d,t,s):
    v=bound(d,t,s)
    return v is not None and v>0

chosen={}
for i in (1,2,3):
    common=set.intersection(*(set(d['intervals'][i]) for d in data))
    for t in sorted(common,key=lambda t:min(d['intervals'][i][t] for d in data),reverse=True):
        if all(proved(d,t,(-1)**i) for d in data):
            chosen[i]=t
            break
print("common separators:",chosen)
passed=[]
unresolved=[]
for d in data:
    pts=[]
    for i in (1,2,3):
        if i in chosen:
            pts.append(chosen[i])
        else:
            candidates=sorted(d['intervals'][i],key=d['intervals'][i].get,reverse=True)
            pts.append(next((t for t in candidates if proved(d,t,(-1)**i)),None))
    if all(t is not None for t in pts) and proved(d,Fr(0),1) and proved(d,None,1):
        passed.append((d['key'],tuple(pts)))
    else:
        unresolved.append(d['key'])
print("certified all packings:",len(passed),"of",len(keys),"unresolved:",unresolved)
print("bound methods:",dict(calls))
if len(passed)==len(keys) and len(chosen)==3:
    for t,s in [(Fr(0),1),(chosen[1],-1),(chosen[2],1),(chosen[3],-1),(None,1)]:
        print("t, sign, minimum certified signed value (denominator cleared), F:",
              t,s,min((bound(d,t,s),d['key']) for d in data))
d=next(d for d in data if d['key']==(1,2,3,1))
j=d['reps'].index((63,63,63,3))
G=d['base']+d['delta'][j]
x=sp.Symbol('t')
P=sp.Poly(sum(int(v)*x**i for i,v in enumerate(G)),x)
Q=P.sqf_part()
st=Q.sturm()
def var(signs):
    a=[s for s in signs if s]
    return sum(u!=v for u,v in zip(a,a[1:]))
print("example F masks (1,11,33,1), H masks (63,63,63,3); swallowed flats:",
      int(d['N'][j].sum()))
print("base, correction, erected gamma:",d['base'].tolist(),d['delta'][j].tolist(),G.tolist())
print("squarefree degree and Sturm variations:",
      Q.degree(), var([sp.sign(z.LC())*(-1)**z.degree() for z in st]),
      var([sp.sign(z.eval(0)) for z in st]))
```
