```python
from itertools import combinations, product
from functools import lru_cache, reduce
from collections import Counter
from math import comb, gcd
import numpy as np

I = np.int64
def w(*s):
    return tuple(int(i in s) for i in range(5))
words = [w(),w(*range(5))]+[w(i) for i in range(5)]
words += [w(i,(i+j)%5) for j in (1,2) for i in range(5)]
X = np.array([a+(1,) for a in words],dtype=I)
xp = X.tolist()
cc = tuple(range(6))
@lru_cache(None)
def det(b,c):
    if not b: return 1
    return sum((-1)**(len(b)-1+j)*xp[b[-1]][v]*det(b[:-1],c[:j]+c[j+1:])
               for j,v in enumerate(c) if xp[b[-1]][v])
@lru_cache(None)
def cof(b):
    return tuple((-1)**j*det(b,cc[:j]+cc[j+1:]) for j in cc)
bb,aa,dd = [],[],[]
for b in combinations(range(17),6):
    n = det(b,cc)
    if n:
        bb.append(b); dd.append(abs(n))
        aa.append([[(1 if n>0 else -1)*(-1)**i*x for x in cof(b[:i]+b[i+1:])] for i in cc])
bb,aa,dd = [np.array(x,dtype=I) for x in (bb,aa,dd)]
det.cache_clear()
cof.cache_clear()

perms = [tuple((a+s*i)%5 for i in range(5)) for s in (1,-1) for a in range(5)]
def image(v,g):
    return tuple(v[i] for i in g)
xx,wt,ms = [],[],[]
for m in range(15):
    seen = set()
    src = (product(range(m+1),repeat=5) if m<=6 else
           ((a,b,c,c,b) for a,b,c in product(range(m+1),repeat=3)) if m<=9 else
           ((a,)*5 for a in range(m+1)))
    for v in src:
        if v in seen or sum(v)-3*min(v)>2*m: continue
        rot = int(min(v)==max(v))
        if m<=6:
            o = {image(v,g) for g in perms}
            seen.update(o)
            weights = (len(o),rot,sum(image(a,perms[5])==a for a in o))
        else:
            weights = (0,rot,int(m<=9))
        xx.append(v+(m,)); ms.append(m); wt.append(weights)
xx,ms,wt = [np.array(a,dtype=I) for a in (xx,ms,wt)]

@lru_cache(None)
def roof(p,q,k):
    y = np.array([0,k]+[0]*5+[p]*5+[q]*5,dtype=I)
    C = np.einsum("bi,bij->bj",y[bb],aa)
    ok = np.all(C@X.T>=dd[:,None]*y,axis=1)
    mat = np.column_stack((C[ok],dd[ok]))
    mat = np.unique(mat//np.gcd.reduce(abs(mat),axis=1)[:,None],axis=0)
    return ((xx@mat[:,:6].T)//mat[:,6]).min(axis=1)
def cyc(a,n):
    t = np.zeros(a*n+1,dtype=I)
    t[::a] = [(-1)**i*comb(n,i) for i in range(n+1)]
    return t
D = (cyc(1,7),np.convolve(cyc(1,2),cyc(5,1)),np.convolve(cyc(1,3),cyc(2,2)))
B = (cyc(1,7),cyc(5,3),cyc(2,5))
def calc(h,k,p,q):
    # No permutation of the columns here: keep lower transformed
    # adjacent pairs at h-p and diagonal pairs at h-q.
    f = 1+roof(p,q,k)+roof(h-p,h-q,4*h)-h*(xx[:,:5].sum(axis=1)-ms)
    assert np.min(f)>=0
    N = np.array([wt[ms==m].T@f[ms==m] for m in range(15)])
    traces,defects = [],[]
    for i in range(3):
        n = len(B[i])-1
        num = np.convolve(B[i],N[:n,i])[:n]
        a = np.convolve(D[i],N[:7,i])[:7]
        z = np.polynomial.polynomial.polysub(np.convolve(D[i],num),np.convolve(B[i],a))
        defects.append(tuple(int(x) for x in z))
        traces.append(a)
    E,R,S = traces
    raw = np.array([E+4*R+5*S,E+4*R-5*S,2*(E-R)]).T
    assert (raw%10==0).all()
    return N,np.array(traces).T,raw//10,tuple(not any(x) for x in defects)
results = {}
for h,k in product(range(1,4),repeat=2):
    for p,q in combinations(range(-2,3),2):
        results[h,k,p,q] = calc(h,k,p,q)
print("Joint distribution (polynomial at E,R,S; any negative multiplicity in degrees <=6):")
print(Counter((v[3],bool((v[2]<0).any())) for v in results.values()))
interesting = [x for x,v in results.items() if (v[2]<0).any()]
print("Negative (degree,irrep,multiplicity) distribution:",
      Counter((int(i),int(j),int(results[x][2][i,j])) for x in interesting
              for i,j in np.argwhere(results[x][2]<0)))

def obstruction(x):
    h,k,p,q = x
    V = np.array([words[0]+(-h,),words[0]+(0,),words[1]+(0,),words[1]+(k,)]
                 +[a+(0,) for a in words[2:7]]+[a+(p,) for a in words[7:12]]
                 +[a+(q,) for a in words[12:]],dtype=I)
    best = None
    for a,b,c,z in product(range(-4,5),repeat=4):
        if reduce(gcd,map(abs,(a,b,c,z)))!=1: continue
        n = np.array([a,b,c,c,b,z],dtype=I)
        score = V@n
        Q = V[score==score.max()]
        if len(Q)<3: continue
        # A nonvertical facet of the audit is not needed: any exposed
        # face with >2 vertices and no subgroup-fixed vertex suffices.
        if a==b==c and all(min(v[:5])!=max(v[:5]) for v in Q):
            subgroup = "C5"
        elif all(tuple(v[:5])!=image(v[:5],perms[5]) for v in Q):
            subgroup = "reflection i->-i"
        else: continue
        cand = (int(abs(n).sum()),len(Q),tuple(map(int,n)),int(score.max()),
                subgroup,tuple(tuple(map(int,v)) for v in Q))
        if best is None or cand<best: best=cand
    return best
if interesting:
    pool = [x for x in interesting if all(results[x][3])] or interesting
    certs = [(obstruction(x),x) for x in pool]
    cert,x = min((c,x) for c,x in certs if c is not None)
    N,T,M,pol = results[x]
    print("Explicit near-miss (H,K,p,q)",x,"polynomial at E,R,S",pol)
    print("N0..6",N[:7].tolist(),"phi traces",T.tolist(),"multiplicities",M.tolist())
    print("Obstruction (L1,#vertices,normal,max,subgroup,vertices)",cert)
```
