```python
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from fractions import Fraction
from math import comb, exp, log, frexp, ldexp, gcd
from time import monotonic
import numpy as np

start = monotonic()

def ix(h,i,j):
    return i*(2*h+3-i)//2+j

@lru_cache(None)
def grid(h):
    return tuple(np.array(v,dtype=np.intp) for v in zip(*(
        (i,j,h-i-j) for i in range(h+1) for j in range(h-i+1))))

def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(maxsize=7)
def stencil(n,r):
    h,s,H = n//2,n%2,(n+r)//2
    t = {}
    for par in (0,1):
        for i in range(r+1):
            a = [ch(2*l+par+r-i,i) for l in range(h+1)]
            b = [ch(2*l+par+r-i-1,i-1) for l in range(h+1)]
            t[par,i] = a,b,max(a)
    @lru_cache(None)
    def ar(par,i,obj):
        return tuple(np.array(v,dtype=object if obj else np.int64) for v in t[par,i][:2])
    out = []
    for i in range(r+1):
        for j in range(r-i+1):
            k = r-i-j
            da,db,dc = (1-s+r)//2-i,(s+r)//2-j,(s+r)//2-k
            L,M,Q = max(0,-da),max(0,-db),max(0,-dc)
            g = h-L-M-Q
            if g<0:
                continue
            I,J,K = grid(g)
            I,J,K = I+L,J+M,K+Q
            obj = 6*t[1-s,i][2]*t[s,j][2]*t[s,k][2]>=2**63
            a,ap = (v[I] for v in ar(1-s,i,obj))
            b,bp = (v[J] for v in ar(s,j,obj))
            c,cp = (v[K] for v in ar(s,k,obj))
            w = (a*b-ap*bp)*c-(a*bp+ap*b+2*ap*bp)*cp
            keep = w!=0
            if np.any(keep):
                out.append((ix(H,I+da,J+db)[keep],ix(h,I,J)[keep],w[keep]))
    return out

@lru_cache(maxsize=80)
def F(p):
    if not p:
        return np.array([1],dtype=object)
    h = sum(p)//2
    f = F(p[:-1])
    out = np.zeros((h+1)*(h+2)//2,dtype=object)
    for targets,sources,w in stencil(sum(p[:-1]),p[-1]):
        out[targets] += f[sources]*w
    return out

@lru_cache(None)
def size(p):
    if not p:
        return 1
    n,r = sum(p[:-1]),p[-1]
    c,rem = divmod((n+1)*comb(n+2*r+1,r),n+2*r+1)
    assert rem==0
    return c*size(p[:-1])

@lru_cache(None)
def transform(d):
    return [[comb(d-2*j,k-j) for j in range(k)] for k in range(d//2+1)]

def gamma(row):
    d = len(row)-1
    assert row==row[::-1]
    g = []
    for k,m in enumerate(transform(d)):
        g.append(int(row[k])-sum(c*v for c,v in zip(m,g)))
    assert min(g)>0
    return g

def dyad(v):
    m,e = frexp(v)
    return ldexp(round(m*2**33),e-33)

def sign(g,a,b):
    z = g[-1]
    if b&(b-1)==0:
        t = b.bit_length()-1
        for j,c in enumerate(reversed(g[:-1]),1):
            z = (c<<(j*t))-a*z
    else:
        t = 1
        for c in reversed(g[:-1]):
            t *= b
            z = c*t-a*z
    return (z>0)-(z<0)

def brackets(g):
    q = len(g)-1
    if not q:
        return [],"constant"
    if q==1:
        v = Fraction(g[0],g[1])
        return [(v,float(v),v)],"linear"
    lg = np.array([log(c) for c in g])
    scale = (lg[0]-lg[-1])/q
    a = lg+scale*np.arange(q+1)
    w = np.exp(a-max(a))
    for rev in (False,True):
        rr = np.roots(w if rev else w[::-1])
        if not np.all((rr.imag==0)&(rr.real<0)):
            continue
        vs = -rr.real
        vs = sorted(exp(scale)/vs if rev else exp(scale)*vs)
        out = []
        last,s = 0,1
        for v in vs:
            l,r = dyad(v*(1-1e-6)),dyad(v*(1+1e-6))
            if not (last<l<r and sign(g,*l.as_integer_ratio())==s and
                    sign(g,*r.as_integer_ratio())==-s):
                break
            out.append((l,float(v),r))
            last,s = r,-s
        if len(out)==q:
            return out,"dyadic"
    import sympy as sp
    P = sp.Poly.from_list(g[::-1],sp.Symbol("x"),domain=sp.ZZ)
    iv = P.intervals()
    if sum(m for _,m in iv)!=q:
        return None,"suspect"
    out = []
    sq = P.sqf_part()
    for (a,b),m in reversed(iv):
        if a!=b:
            while b==0:
                a,b = sq.refine_root(a,b,steps=8)
            a,b = sq.refine_root(a,b,eps=abs(b)/10**9)
        assert b<0
        l,r = Fraction(-b),Fraction(-a)
        out.extend([(l,float((l+r)/2),r)]*m)
    return out,"isolation"

def primitive(g):
    while g and not g[-1]:
        g.pop()
    if g:
        c = reduce(gcd,g)
        g = [a//abs(c) for a in g]
    return g

def sturm(g):
    # Positive scaling at every pseudo-division step preserves Sturm signs.
    u = primitive(list(g))
    v = primitive([i*u[i] for i in range(1,len(u))])
    seq = [u]
    while v:
        seq.append(v)
        r = u[:]
        while r and len(r)>=len(v):
            a,b = r[-1],v[-1]
            k = len(r)-len(v)
            r = [abs(b)*x for x in r]
            a = a if b>0 else -a
            for j,c in enumerate(v):
                r[j+k] -= a*c
            r = primitive(r)
        u,v = v,[-a for a in r]
    def var(signs):
        signs = [1 if a>0 else -1 for a in signs if a]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return (len(seq[-1])-1,
            var([p[-1]*(-1)**(len(p)-1) for p in seq]),
            var([p[0] for p in seq]),var([p[-1] for p in seq]))

# Independent reconstruction, no Good inversion or transition stencils.
# H=F(A,B,C). The inverse map is x=A-uBC and cyclically, hence
# u*dH/du=((A-x)*d/dx+(B-y)*d/dy+(C-z)*d/dz) H.
@lru_cache(None)
def ABC(l):
    if not l:
        return ({(1,0,0):1},{(0,1,0):1},{(0,0,1):1})
    A = defaultdict(int)
    for k in range(l):
        for (a,b,c),v in ABC(k)[1].items():
            for (i,j,h),w in ABC(l-1-k)[2].items():
                A[a+i,b+j,c+h] += v*w
    return (dict(A),{(b,a,c):v for (a,b,c),v in A.items()},
            {(c,b,a):v for (a,b,c),v in A.items()})

@lru_cache(None)
def shifts(l):
    m = defaultdict(lambda:[0,0,0])
    for j,d in enumerate(ABC(l)):
        for abc,v in d.items():
            a = list(abc)
            a[j] -= 1
            m[tuple(a)][j] += v
    return dict(m)

def independently(p):
    n = 0
    f = np.array([1],dtype=object)
    for r in p:
        layers = [f]
        for k in range(1,r+1):
            H = (n+k)//2
            o = np.zeros((H+1)*(H+2)//2,dtype=object)
            for l in range(1,k+1):
                h,s = divmod(n+k-l,2)
                for (ax,ay,az),(cx,cy,cz) in shifts(l).items():
                    dx,dy,dz = (1-s+ax)//2,(s+ay)//2,(s+az)//2
                    L,M,Q = max(0,-dx),max(0,-dy),max(0,-dz)
                    if h<L+M+Q:
                        continue
                    I,J,K = grid(h-L-M-Q)
                    I,J,K = I+L,J+M,K+Q
                    assert (n+k+1)*(cx+cy+cz)<2**63
                    w = cx*(2*I+1-s)+cy*(2*J+s)+cz*(2*K+s)
                    o[ix(H,I+dx,J+dy)] += layers[k-l][ix(h,I,J)]*w
            assert not np.any(o%k)
            layers.append(o//k)
        f,n = layers[-1],n+r
    return f

champ = (1,19,25,25,25,25)
direct = independently(champ)
assert list(direct)==list(F(champ)) and sum(direct)==size(champ)
def rowof(f,h,i):
    a = ix(h,i,0)
    return list(map(int,f[a:a+h-i+1]))

row = rowof(direct,60,7)
g = gamma(row)
print("independent direct A,B,C reconstruction:",champ,"i",7,
      "all",len(direct),"entries agree; elapsed",round(monotonic()-start,1),flush=True)
print("row degree, constant, value at 1",len(row)-1,row[0],sum(row))
print("Sturm (gcd degree,V(-inf),V(0),V(+inf)): row",sturm(row),"gamma",sturm(g))
for a in (11998878,16456049):
    print("G(-v) signs for v=a/10^8 and (a+1)/10^8",a,
          sign(g,a,10**8),sign(g,a+1,10**8))
print("closest-row checks finished",round(monotonic()-start,1),flush=True)

def weak(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in weak(n-i,k-1):
                yield (i,)+tail

family = set()
for deficits in weak(6,5):
    longs = tuple(25-a for a in deficits)
    for j in range(6):
        family.add(longs[:j]+(1,)+longs[j:])
todo = sorted(family)[971:]
assert len(todo)==289
methods = Counter()
neg = minusone = rowdeg = 0
best = None
floor_bound = 10**12
envelopes = [0,Fraction(10**12)]
for p in todo:
    f = F(p)
    assert sum(f)==size(p)
    for i in range(1,60):
        d = 60-i
        row = rowof(f,60,i)
        g = gamma(row)
        bs,method = brackets(g)
        if bs is None:
            check = rowof(independently(p),60,i)
            assert check==row
            from sympy import Poly, Symbol, ZZ
            P = Poly.from_list(row[::-1],Symbol("t"),domain=ZZ)
            sq = list(map(int,P.sqf_part().all_coeffs()[::-1]))
            print("CANDIDATE",p,i,"row ascending",check,"square-free degree",
                  len(sq)-1,"Sturm",sturm(sq),flush=True)
            raise SystemExit
        methods[method] += 1
        q = len(g)-1
        neg += q
        minusone += d-2*q
        rowdeg += d
        if i==7:
            envelopes = [max(envelopes[0],bs[15][2]),min(envelopes[1],bs[16][0])]
        for j in range(q-1):
            a,b = bs[j][2].as_integer_ratio()
            c,e = bs[j+1][0].as_integer_ratio()
            floor_bound = min(floor_bound,10**6*c*b//(e*a))
            rec = (log(bs[j+1][1]/bs[j][1]),p,i,j,bs[j][1],bs[j+1][1])
            if best is None or rec<best:
                best = rec

print("remaining 289: methods",dict(methods),"negative gamma roots",neg,
      "minus-one roots",minusone,"row degree total",rowdeg,"closest",best)
print("remaining 289: minimum certified adjacent ratio at least",floor_bound,"/10^6")
print("combined 1260 row-7 profiles: root #16 upper and root #17 lower (magnitudes)",
      max(Fraction(envelopes[0]),Fraction(8245574795,68719476736)),
      min(Fraction(envelopes[1]),Fraction(5473715673,34359738368)))
print("combined family: profiles",971+len(todo),"rows",59*(971+len(todo)),
      "negative gamma roots",844770+neg,"minus-one roots",29130+minusone,
      "row degree total",1718670+rowdeg,"elapsed",round(monotonic()-start,1))
```
