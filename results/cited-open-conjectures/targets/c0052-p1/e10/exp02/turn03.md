```python
from math import comb, gcd
from functools import reduce, cache
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
import numpy as np
from scipy.spatial import ConvexHull

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def gamma(q):
    d = len(q)-1
    assert q == q[::-1]
    g = []
    for j in range(d//2+1):
        g.append(q[j]-sum(v*C(d-2*k,j-k) for k,v in enumerate(g)))
    return tuple(g)

def row(h,R):
    a,b,c = h
    r = 2*R+1
    i = 7-b-2*c
    X,x = C(r-i,i-a),C(r-i-1,i-1-a)
    q = []
    for l in range(7):
        v,w = 2*l+1,13-2*l
        val = 0
        for s in range(b+1):
            j,k = R+s+c-l,R+b-s+c-6+l
            Y,y = C(v+j,v),C(v+j-1,v)
            Z,z = C(w+k,w),C(w+k-1,w)
            val += C(b,s)*(X*(Y*Z-y*z)-x*(Y*z+y*Z+2*y*z))
        q.append(val)
    return gamma(q)

H = [(a,b,c) for a in range(8) for b in range(8-a)
     for c in range((7-a-b)//2+1)]
rays = {}
signs = Counter()
for h in H:
    s = [row(h,7+n) for n in range(22)]
    dif = []
    while s:
        dif.append(s[0])
        s = [tuple(y-x for x,y in zip(p,q)) for p,q in zip(s,s[1:])]
    assert row(h,101) == tuple(sum(C(94,j)*u[k] for j,u in enumerate(dif))
                               for k in range(4))
    for j,u in enumerate(dif):
        signs['nonzero' if any(u) else 'zero'] += 1
        if any(u):
            assert min(u)>0
            g = reduce(gcd,u)
            rays.setdefault(tuple(v//g for v in u),(h,j))

P = list(rays)
pts = np.array([[x/sum(u) for x in u[:3]] for u in P])
V = [P[int(i)] for i in sorted(ConvexHull(pts).vertices)]
print("Newton vectors",dict(signs),"primitive rays",len(P))
print("proposed generators: (state, difference order), primitive (A,B,C,D)")
for v in V:
    print(rays[v], v)

def det3(m):
    (a,b,c),(d,e,f),(g,h,i) = m
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

# Cramer's rule proves cone membership; the floating hull made no decisions
# used in the certificate other than proposing which integer rays to try.
tets = []
for ids in combinations(range(len(V)),4):
    m = [V[i] for i in ids]
    forms = [tuple((-1)**(i+j)*det3([v[:j]+v[j+1:] for l,v in enumerate(m) if l!=i])
                   for j in range(4)) for i in range(4)]
    den = dot(forms[0],m[0])
    if den:
        sign = 1 if den>0 else -1
        tets.append((ids,abs(den),[tuple(sign*x for x in f) for f in forms]))

used = Counter()
for p in P:
    for ids,den,forms in tets:
        w = [dot(p,f) for f in forms]
        if min(w)>=0:
            assert all(den*p[k] == sum(w[j]*V[i][k] for j,i in enumerate(ids))
                       for k in range(4))
            used[ids] += 1
            break
    else:
        raise AssertionError(("ray outside proposed cone",rays[p],p))
print("exact cone members",sum(used.values()),"independent generator quadruples",len(tets),
      "quadruples used",len(used))

def disc(u):
    a,b,c,d = u
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def pol24(vs):
    return sum((-1)**(4-k)*disc(tuple(map(sum,zip(*ss))))
               for k in range(1,5) for ss in combinations(vs,k))

entries = []
for ids in combinations_with_replacement(range(len(V)),4):
    value = pol24([V[i] for i in ids])
    if ids[0]==ids[-1]:
        assert value == 24*disc(V[ids[0]])
    entries.append((value,ids))
print("24 times cubic discriminant polarization (-,0,+)",
      tuple(sum(((x>0)-(x<0))==k for x,_ in entries) for k in (-1,0,1)))
print("minimum polarized entry and generator indices (zero-based)",min(entries))

# Independent check of actual slices using U=x+uVW, V=y+uUW, W=z+uUV,
# with no determinant formula. Homogeneity recovers each suppressed x power.
def direct(word,d):
    cap = 2*d+2
    f = {(1,0,0):1}
    def addprod(out,p,q):
        for (i,j),v in p.items():
            for (k,l),w in q.items():
                if i+j+k+l<=cap:
                    out[i+k,j+l] += v*w
    for r in word:
        series = [[{(0,0):1}],[{(1,0):1}],[{(0,1):1}]]
        for m in range(1,r+1):
            for typ in range(3):
                out = defaultdict(int)
                for k in range(m):
                    addprod(out,series[(typ+1)%3][k],series[(typ+2)%3][m-1-k])
                series[typ].append(out)
        @cache
        def coeff(src,m):
            if not any(src):
                return {(0,0):1} if m==0 else {}
            typ = next(i for i,v in enumerate(src) if v)
            rem = tuple(v-(i==typ) for i,v in enumerate(src))
            out = defaultdict(int)
            for k in range(m+1):
                addprod(out,series[typ][k],coeff(rem,m-k))
            return out
        nxt = defaultdict(int)
        for src,val in f.items():
            for (y,z),v in coeff(src,r).items():
                nxt[sum(src)+r-y-z,y,z] += val*v
        coeff.cache_clear()
        f = nxt
    i = sum(word)//2-d
    return tuple(f.get((2*i,2*j+1,2*(d-j)+1),0) for j in range(d+1))

q = direct((13,1,2,1),5)
assert gamma(q) == (27998334,769604472,1650928552)
word = (2,2,15)
q = direct(word,6)
g = gamma(q)
# Prefix (2,2) is 3x^3(y^2+z^2)+x(y^2+z^2)^2+8x(yz)^2.
terms = [(3*C(3,a),row((a,1,0),7)) for a in range(4)]
terms += [(1,row((a,2,0),7)) for a in range(2)]
terms += [(8,row((a,0,1),7)) for a in range(2)]
assert g == tuple(sum(m*v[k] for m,v in terms) for k in range(4))
print("actual word",word,"i",sum(word)//2-6,"slice",q,"gamma",g,"discriminant",disc(g))
```
