```python
from collections import defaultdict, Counter
from functools import cache
from fractions import Fraction
from itertools import product, combinations
from math import comb, factorial
import numpy as np
from scipy.optimize import linprog

# Try to certify the entire search range, not just the sampled restrictions.
# A local type records all line occupancies inside one ambient plane.
def plane_types(q):
    mul4 = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    pts = [v for v in product(range(q),repeat=3)
           if next((a for a in v if a),0)==1]
    def orth(u,v):
        if q==3:
            return sum(a*b for a,b in zip(u,v))%3==0
        return (mul4[u[0]][v[0]]^mul4[u[1]][v[1]]^mul4[u[2]][v[2]])==0
    lines = [sum(1<<i for i,v in enumerate(pts) if orth(u,v)) for u in pts]
    V = len(pts)
    assert V==q*q+q+1 and all(L.bit_count()==q+1 for L in lines)
    code = [1<<(5*i) for i in range(q+2)]
    seen = set()
    for s in range(1<<(V-1)):
        seen.add((s.bit_count(),sum(code[(s&L).bit_count()] for L in lines)))
    out = set()
    for p,c in seen:
        a = tuple((c>>(5*l))&31 for l in range(q+2))
        assert sum(a)==V and sum(l*t for l,t in enumerate(a))==(q+1)*p
        out.add((p,a))
        out.add((V-p,a[::-1]))
    return sorted(out)

W = 192
B = 1<<W
assert (1<<32)*factorial(32)<B

@cache
def rank(a,b,c):
    return min(4,a+b+c,2+b+c,3+c)

@cache
def nullity(a,b,c):
    r = rank(a,b,c)
    if ((a and rank(a-1,b,c)<r) or (b and rank(a,b-1,c)<r)
        or (c and rank(a,b,c-1)<r)):
        return -1
    return a+b+c-r

@cache
def orbit(a,b,c):
    h = nullity(a,b,c)
    assert h>=0
    if a+b+c==0:
        return 1
    v = [0]*(h+1)
    for i in range(a+1):
        for j in range(b+1):
            t = comb(a,i)*comb(b,j)
            for k in range(c+1):
                u = nullity(i,j,k)
                if u>=0 and (i,j,k)!=(a,b,c):
                    assert u<h
                    v[h-u] += t*comb(c,k)*orbit(i,j,k)
    z = sum((-1)**d*((s<<(W*(d+1)))-s) for d,s in enumerate(v) if s)
    t,r = divmod(z,B-1)
    assert not r
    return (-1)**h*(1<<(W*h))-t

@cache
def G(n,l,p):
    a,b = l,p-l if p else 0
    c = n-a-b
    assert min(a,b,c)>=0 and nullity(a,b,c)==n-4
    z = orbit(a,b,c)
    D = n-5
    h = [(z>>(W*j))&(B-1) for j in range(D+1)]
    assert z>>(W*(D+1))==0 and h==h[::-1]
    g = []
    for j in range(D//2+1):
        g.append(h[j]-sum(v*comb(D-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)

@cache
def delta(n,l,p):
    u = G(n,0,0)
    if (0<l<3) or (0<p<4):
        return (0,)*len(u)
    g = G(n,l,p)
    if l and p:
        return tuple(v-a-b+c for v,a,b,c in zip(g,G(n,l,0),G(n,0,p),u))
    return tuple(v-a for v,a in zip(g,u))

def eval_scaled(g,a,b):
    # b^d G(a/b), ascending coefficients.
    t,bp = g[-1],1
    for v in reversed(g[:-1]):
        bp *= b
        t = a*t+bp*v
    return t

def lobes(g):
    grid = []
    for e in range(-48,10):
        for s in range(16,32):
            t = Fraction(s*(1<<max(0,e-4)),1<<max(0,4-e))
            a,b = t.as_integer_ratio()
            v = eval_scaled(g,-a,b)
            if v:
                grid.append((v>0,Fraction(abs(v),eval_scaled(g,a,b)),a,b))
    groups = []
    for sign,score,a,b in grid:
        if not groups or groups[-1][0]!=sign:
            groups.append((sign,[]))
        groups[-1][1].append((score,a,b))
    assert len(groups)==len(g) and groups[0][0]
    return [sorted(pts,reverse=True) for _,pts in groups[1:-1]]

def certificate_run(q,n,types):
    N,V = (q+1)*(q*q+1),q*q+q+1
    u = G(n,0,0)
    d = len(u)-1
    rows,features,sizes = [],[],[]
    for p,h in types:
        if not max(0,n-q**3)<=p<=n-2:
            continue
        # The plane-only and mixed terms cancel even for an unspanned
        # plane, or one with a coloop: its unique long line implies the
        # plane constraint if it has all or all but one selected point.
        corr = [v*(q+1) for v in delta(n,0,p)]
        for l in range(3,q+2):
            if h[l]:
                dl,dm = delta(n,l,0),delta(n,l,p) if p>=4 else (0,)*len(u)
                for j in range(d+1):
                    corr[j] += h[l]*(dl[j]+(q+1)*dm[j])
        rows.append(tuple((q+1)*v+N*c for v,c in zip(u,corr)))
        sizes.append(p)
        features.append((1,p,comb(p,2),
                         (q+1)*comb(p,3)-q*sum(m*comb(l,3) for l,m in enumerate(h)),
                         *(h[l]*((q+1)*(p-l)-(n-l)) for l in range(3,q+2))))
    # The mean row over all N ambient planes is exactly (q+1)*Gamma.
    # Known feature sums: points, pairs, collinear/noncollinear triples,
    # and the partition of the outside of each line by its pencil.
    rhs = (N,V*n,(q+1)*comb(n,2),(q+1)*comb(n,3),*(0 for _ in range(3,q+2)))
    M = np.array(features,dtype=float).T
    scales = np.maximum(1,np.max(np.abs(M),axis=1))
    mat = M/scales[:,None]
    target = np.array(rhs)/(N*scales)
    ps = sorted(set(sizes))
    S1,S2 = rhs[1],2*rhs[2]+rhs[1]
    vertices = []
    for i,j,k in combinations(ps,3):
        v = ( (S2-(j+k)*S1+j*k*N)*(k-j),
             -(S2-(i+k)*S1+i*k*N)*(k-i),
              (S2-(i+j)*S1+i*j*N)*(j-i))
        if min(v)>=0:
            den = (j-i)*(k-i)*(k-j)
            assert sum(v)==N*den
            vertices.append((i,j,k,*v,den))
    assert vertices
    def vertex_bound(z,C):
        mins = {}
        for p,v in zip(sizes,z):
            if p not in mins or v<mins[p]:
                mins[p]=v
        best = None
        for i,j,k,a,b,c,den in vertices:
            val = a*mins[i]+b*mins[j]+c*mins[k]
            if val<=0:
                return None
            if best is None or val*best[1]<best[0]*den:
                best = (val,den)
        return Fraction(best[0],N*C*best[1])
    def lp_bound(z,C):
        # Float LP only suggests a dual vector. The certified bound below
        # uses integer arithmetic and is valid for ANY suggested vector.
        obj = np.array([v/C for v in z])
        sol = linprog(obj,A_eq=mat,b_eq=target,bounds=(0,None),method="highs")
        if not sol.success:
            return None
        den = 1<<35
        y = tuple(int(round(den*t)) for t in sol.eqlin.marginals/scales)
        resid = min(den*v-C*sum(a*b for a,b in zip(y,f))
                    for f,v in zip(features,z))
        num = C*sum(a*b for a,b in zip(y,rhs))+N*resid
        return Fraction(num,den*N*C) if num>0 else None
    counts = Counter()
    missing,certs = [],[]
    margin = Fraction(1)
    for j,grid in enumerate(lobes(u),1):
        sg = (-1)**j
        success = False
        for method,bound in (("moments",vertex_bound),("pencilLP",lp_bound)):
            for score,a,b in grid:
                C = (q+1)*sg*eval_scaled(u,-a,b)
                assert C>0
                z = [sg*eval_scaled(row,-a,b) for row in rows]
                low = bound(z,C)
                if low is not None:
                    counts[method] += 1
                    certs.append((a,b,method))
                    margin = min(margin,low)
                    success = True
                    break
            if success:
                break
        if not success:
            missing.append(j)
    return counts,missing,certs,margin

for q in (3,4):
    types = plane_types(q)
    print("q, plane types:",q,len(types),flush=True)
    total = Counter()
    full = []
    worst = Fraction(1)
    for n in range(12,33):
        counts,missing,certs,margin = certificate_run(q,n,types)
        total.update(counts)
        worst = min(worst,margin)
        if not missing:
            full.append(n)
        print("q,n",q,n,"certified",dict(counts),"unresolved lobes",missing,
              "separators" if n==32 else "",certs if n==32 else "",flush=True)
    k = 0
    while worst*(1<<k)<1:
        k+=1
    print("SUMMARY",q,"all lobes certified at n",full,"lobe totals",dict(total),
          "every successful bound >= 2^-"+str(k)+" times abs(uniform)",flush=True)
```
