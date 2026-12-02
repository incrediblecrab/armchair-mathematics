```python
from collections import Counter
from functools import cache
from itertools import accumulate, combinations
from math import comb, gcd
from fractions import Fraction

def geometry(q):
    pts = [(0,0,1)] + [(0,1,t) for t in range(q)] + [
        (1,s,t) for s in range(q) for t in range(q)]
    ix = {v:i for i,v in enumerate(pts)}
    inv = [0] + [pow(i,-1,q) for i in range(1,q)]
    def norm(v):
        v = tuple(z % q for z in v)
        h = inv[next(z for z in v if z)]
        return tuple(z*h % q for z in v)
    lines = []
    for a in pts:
        h = next(i for i in range(3) if a[i])
        i,j = [u for u in range(3) if u != h]
        mask = 0
        for s,t in [(0,1)] + [(1,t) for t in range(q)]:
            v = [0,0,0]
            v[i],v[j],v[h] = s,t,-a[i]*s-a[j]*t
            mask |= 1 << ix[norm(v)]
        assert mask.bit_count() == q+1
        lines.append(mask)
    return pts,ix,norm,lines

def experiment_cases(q,pts,ix,norm,lines):
    N = len(pts)
    allpts = (1 << N)-1
    data = {}
    def add(F,T,description,mass,orbits):
        hist = Counter(((F & L).bit_count(), (T & L).bit_count()) for L in lines)
        key = (F.bit_count(),T.bit_count(),tuple(sorted(hist.items())))
        if key not in data:
            data[key] = [description,0,0,F,T]
        data[key][1] += mass
        data[key][2] += orbits

    if q <= 3:
        # A coordinate cycle and E_12(1) generate the projective group here.
        perms = [[ix[norm(v)] for v in images] for images in (
            [(y,z,x) for x,y,z in pts], [(x+y,y,z) for x,y,z in pts])]
        images = [[0]*(1 << N) for _ in perms]
        tern = [0]*(1 << N)
        for mask in range(1,1 << N):
            bit = mask & -mask
            j = bit.bit_length()-1
            tern[mask] = tern[mask-bit] + 3**j
            for p,A in zip(perms,images):
                A[mask] = A[mask-bit] | (1 << p[j])
        seen = bytearray(3**N)
        for F in range(1 << N):
            if F.bit_count()<3 or any(F & L == F for L in lines):
                continue
            avail = allpts ^ F
            T = avail
            while True:
                k = tern[F] + 2*tern[T]
                if not seen[k]:
                    seen[k] = 1
                    queue = [(F,T)]
                    for f,t in queue:
                        for A in images:
                            u,v = A[f],A[t]
                            h = tern[u] + 2*tern[v]
                            if not seen[h]:
                                seen[h] = 1
                                queue.append((u,v))
                    add(F,T,("masks",F,T),len(queue),1)
                if not T:
                    break
                T = (T-1) & avail
        expected = sum(1 << (N-f.bit_count()) for f in range(1 << N)
                       if f.bit_count()>=3 and not any(f & L == f for L in lines))
        assert sum(v[1] for v in data.values()) == expected
    else:
        tri = sum(1 << ix[v] for v in ((1,0,0),(0,1,0),(0,0,1)))
        conic = (1 << ix[(0,0,1)]) | sum(1 << ix[(1,t,t*t%q)] for t in range(q))
        if q <= 7:
            choices = range(N)
            maxsize = 3 if q==5 else 2
        else:
            normals = [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,1,0),
                       (1,0,1),(0,1,1),(1,-2,1),(1,2,3)]
            choices = [ix[norm(v)] for v in normals]
            maxsize = len(choices)
        unions = {}
        for k in range(maxsize+1):
            for inds in combinations(choices,k):
                U = 0
                for i in inds:
                    U |= lines[i]
                unions.setdefault(U,inds)
        for v in ((1,0,0),(0,0,1),(1,1,1)):
            pencil = [i for i,L in enumerate(lines) if L >> ix[v] & 1]
            U = 0
            for j,i in enumerate(pencil,1):
                U |= lines[i]
                unions.setdefault(U,tuple(pencil[:j]))
        for name,F in (("triangle",tri),("conic",conic)):
            seen = set()
            for U,inds in unions.items():
                for complement in (False,True):
                    T = ((allpts ^ U) if complement else U) & (allpts ^ F)
                    if T not in seen:
                        seen.add(T)
                        add(F,T,(name,"off" if complement else "on",inds),1,0)
    return data

# 1+...+x^gap times each polynomial, with a minus sign.
def negJ(d,terms,initial_monomial=False):
    a = [0]*(d+2)
    if initial_monomial:
        a[d] = 1
    for mult,h,gap in terms:
        for i,z in enumerate(h):
            v = mult*z
            a[i] -= v
            a[i+gap+1] += v
    return tuple(accumulate(a[:-1]))

def calculator(q):
    @cache
    def G(n,k):
        if k<0 or k>n: return 0
        if k==0 or k==n: return 1
        return G(n-1,k-1) + q**k*G(n-1,k)

    # Signed augmented polynomial on the lower interval of a full point fiber.
    @cache
    def aff(k):
        return negJ(k+1,[(1,(1,),k+1)] + [
            (G(k,i)*q**(k-i),aff(i),k-i) for i in range(k)])

    # Within one projection line, v is the number of surviving thin directions.
    @cache
    def types(k,i,a,b):
        if a==0:
            return ((b,1),) if i==0 and b>=2 else ()
        s = q**(k-i)
        D = Counter({b:1})                         # zero map
        D[1] += b*(s-1)                            # kernel a thin point
        D[0] += (q+1-b)*(s-1) + (s-1)*(s-q)       # other point or injective
        assert sum(D.values()) == s*s
        return tuple((v,c*G(k,i)) for v,c in D.items() if c and a+v>=2)

    @cache
    def line(k,a,b):
        terms = [(1,(1,),k+2),(b,aff(0),k+1)]
        for i in range(k+1):
            if a:
                terms.append((a*G(k,i)*q**(k-i),aff(i),k+1-i))
            if i<k:
                terms.extend((c,line(i,a,v),k-i) for v,c in types(k,i,a,b))
        return negJ(k+2,terms)

    # All projection-three spaces are spanned. Sum their flag suffix once.
    @cache
    def high(d):
        return negJ(d,[(G(d,j),high(d-j),j) for j in range(1,d+1)],True)
    @cache
    def suffix(d,p):
        return negJ(d+3-p,[(G(d,j)*q**((3-p)*(d-j)),high(d-j),j+3-p)
                            for j in range(d+1)],True)

    @cache
    def feature(m,kind,a=0,b=0):
        r = m+3
        out = [0]*(r+1)
        def term(c,u,v):
            for i,h in enumerate(u):
                for j,z in enumerate(v):
                    out[i+j] += c*h*z
        if kind=="bottom":
            term(1,(1,),suffix(m,0))
        elif kind=="thin":
            term(1,aff(0),suffix(m,1))
        elif kind=="full":
            for i in range(m+1):
                term(G(m,i)*q**(m-i),aff(i),suffix(m-i,1))
        else:
            for i in range(m+1):
                for v,c in types(m,i,a,b):
                    term(c,line(i,a,v),suffix(m-i,2))
        return tuple(out)

    def evaluate(r,key):
        m,n = r-3,r-1
        f,t,hist = key
        terms = [(1,feature(m,"bottom")),(f,feature(m,"full")),(t,feature(m,"thin"))]
        terms.extend((c,feature(m,"line",a,b)) for (a,b),c in hist)
        H = tuple((-1)**r*sum(c*h[i] for c,h in terms) for i in range(r+1))
        assert H[-1]==0 and H[:-1]==H[:-1][::-1]
        gam = []
        for j in range(n//2+1):
            gam.append(H[j]-sum(g*comb(n-2*i,j-i) for i,g in enumerate(gam)))
        assert all(g>0 for g in gam)
        return tuple(gam),H[:-1]
    return evaluate

def primitive(h):
    c = gcd(*h)
    return [v//c for v in h]

def variations(vals):
    s = [v>0 for v in vals if v]
    return sum(a!=b for a,b in zip(s,s[1:]))

def sturm(g):
    if len(g)==1: return 0,0
    chain = [primitive(g),primitive([i*g[i] for i in range(1,len(g))])]
    while len(chain[-1])>1:
        u,v = chain[-2][:],chain[-1]
        while len(u)>=len(v):
            shift = len(u)-len(v)
            c = u[-1]*(1 if v[-1]>0 else -1)
            u = [a*abs(v[-1]) for a in u]
            for j,a in enumerate(v):
                u[j+shift] -= c*a
            while u and not u[-1]:
                u.pop()
            if u:
                u = primitive(u)
        if not u: break
        chain.append([-a for a in u])
    distinct = variations([h[-1]*(-1)**(len(h)-1) for h in chain])-variations(
        [h[0] for h in chain])
    extra = sturm(chain[-1])[1] if len(chain[-1])>1 else 0
    return distinct,distinct+extra

def direct_binary(pts,F,T):
    # Literal Definitions 2.4, 2.8, 3.1 on explicit rank-six subspaces.
    E = []
    for i,(x,y,z) in enumerate(pts):
        u = 4*x+2*y+z
        for w in (range(8) if F>>i&1 else range(1) if T>>i&1 else ()):
            E.append(8*w+u)
    layers = [{1}]
    for k in range(6):
        nxt = set()
        for X in layers[-1]:
            vecs = [u for u in range(64) if X>>u&1]
            for v in E:
                if not X>>v&1:
                    nxt.add(X | sum(1<<(v^u) for u in vecs))
        layers.append(nxt)
    flats = [X for layer in layers for X in sorted(layer)]
    rank = [k for k,layer in enumerate(layers) for X in layer]
    up = [[j for j in range(i+1,len(flats)) if X & flats[j] == X]
          for i,X in enumerate(flats)]
    H = [[0]*max(1,d) for d in rank]
    H[0][0] = 1
    for i,targets in enumerate(up):
        row = {j:[1]+[0]*(rank[j]-rank[i]) for j in targets}
        for j in targets:
            chi = row[j]
            gap = len(chi)-1
            mu = -sum(chi)
            chi[-1] = mu
            for h in up[j]:
                row[h][gap] += mu
            for d,c in enumerate(accumulate(chi[:-1])):
                for e,v in enumerate(H[i]):
                    H[j][e+d] += (-1)**(gap+1)*c*v
    return tuple(map(len,layers)),tuple(H[-1])

for q in (2,3,5,7,11,17,31,61):
    pts,ix,norm,lines = geometry(q)
    data = experiment_cases(q,pts,ix,norm,lines)
    ev = calculator(q)
    print("q",q,"labeled tested",sum(v[1] for v in data.values()),
          "exhaustive orbits" if q<=3 else "orbit count not used",
          sum(v[2] for v in data.values()),"line profiles",len(data),flush=True)
    best = None
    distinct_polys = []
    repeated = 0
    for r in range(6,13):
        checked = {}
        for key,(desc,mass,orbits,F,T) in data.items():
            g,H = ev(r,key)
            if g not in checked:
                checked[g] = sturm(g)
            d,count = checked[g]
            if count != len(g)-1:
                print("CANDIDATE",q,r,desc,"full mask",F,"thin mask",T,
                      "gamma",g,"H*",H,"negative roots distinct/with multiplicity",d,count,flush=True)
                raise SystemExit
            repeated += d!=count
            if r==6:
                A,B,C = g
                R = Fraction(4*A*C,B*B)
                if best is None or R>best[0]:
                    best = (R,desc,g,key,F,T,H)
        distinct_polys.append(len(checked))
    R,desc,g,key,F,T,H = best
    print("distinct gamma counts ranks 6..12",distinct_polys,"repeated-root profiles",repeated,
          "\nmax rank-6 R",R,"at",desc,"gamma",g,"line histogram",key[2],flush=True)
    if q==2:
        layers,literal = direct_binary(pts,F,T)
        assert literal==H
        print("independent literal inversion: flats by rank",layers,"H*",literal,flush=True)
```
