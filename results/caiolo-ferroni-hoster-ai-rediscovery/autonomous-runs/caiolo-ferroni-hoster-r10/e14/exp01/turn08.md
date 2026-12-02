```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial
import sympy as sp

q, n = 5, 60
m, s = q*q, n-1-2*q*q
E, e = (1<<n)-1, 1<<(n-1)
R, A = ((1<<s)-1)<<(2*m), (1<<m)-1
cover = {R|A, R|(A<<m)}
join = lambda i,j: (1<<i)|(1<<(m+j))
cross = {join(i,j) for i in range(m) for j in range(m)}
oldlines, oldplanes = {R}|cross, set(cover)
groups = []
for t in range(s):
    z = 1<<(2*m+t)
    part = defaultdict(int)
    for i in range(m):
        a,b = divmod(i,q)
        part[(b-t*a)%q if t<q else a if t==q else i] |= 1<<i
    if t<=q:
        groups.append([i for i in range(1,m) if part[0]>>i&1])
    for u in part.values():
        oldlines.update((z|u,z|(u<<m)))
        for v in part.values():
            oldplanes.add(z|u|(v<<m))

def bits(f):
    while f:
        b = f&-f
        yield b
        f -= b

def pairtable(lines):
    t = {}
    for l in lines:
        for i,j in combinations(bits(l),2):
            assert i|j not in t
            t[i|j] = l
    return t

oldpair = pairtable(oldlines)
oldin = {p:{oldpair[i|j] for i,j in combinations(bits(p),2)} for p in oldplanes}
u = join(0,0)
principal = {p for p in oldplanes if u&p==u}
opt = {p for p in oldplanes-principal-cover if not(p&u)
       and all((p&f).bit_count()<2 for f in principal)}
f = s-q-1
expected = {1<<(2*m+q+1+c)|join(i,j) for c in range(f)
            for a in range(q+1) for b in range(q+1) if a!=b
            for i in groups[a] for j in groups[b]}
assert expected==opt
Y = []
for c in range(min(f,m-q)):
    v,h = divmod(c,q-1)
    Y += [1<<(2*m+q+1+c)|join(groups[a][j],groups[(a+v+1)%(q+1)][(j+h)%(q-1)])
          for a in range(q+1) for j in range(q-1)]
assert len(Y)==72 and set(Y)<=opt
assert all((p&v).bit_count()<=1 for p,v in combinations(Y,2))

def construct(kind):
    L = {join(i,i) for i in range(m)} if kind=="full" else {u}
    F = {p for p in oldplanes if oldin[p]&L}
    if kind!="full":
        F.update(Y[:kind])
    assert not F&cover and all(l&p in (0,l) for l in L for p in F)
    assert all(not(l&k) and any((l|k)&p==(l|k) for p in F) for l,k in combinations(L,2))
    assert all((p&v).bit_count()<2 or (p&v) in L for p,v in combinations(F,2))
    met = set.union(*(oldin[p] for p in F))
    lines = {l|(e if l in L else 0) for l in oldlines}
    lines.update(e|(1<<i) for i in range(n-1) if all(not(l>>i&1) for l in L))
    planes = {p|(e if p in F else 0) for p in oldplanes}|{l|e for l in oldlines-met}
    assert not any((p|v)==E for p in planes if 2*p.bit_count()>=n for v in planes)
    pt = pairtable(lines)
    assert len(pt)==comb(n,2)
    profile = Counter()
    for p in planes:
        inside = {pt[i|j] for i,j in combinations(bits(p),2)}
        assert all(l&p==l for l in inside)
        profile[p.bit_count(),tuple(sorted(Counter(l.bit_count() for l in inside).items()))] += 1
    return Counter(l.bit_count() for l in lines),profile

# Digit polynomials here count subsets or incidences, not H coefficients.
nb = n+3*n.bit_length()+8
Z = 1<<nb
P = [(1+Z)**i for i in range(n+1)]
coeff = lambda a,i: (a>>(nb*i))&(Z-1)
def entries(a):
    assert a>=0
    while a:
        i = ((a&-a).bit_length()-1)//nb
        c = coeff(a,i)
        yield i,c
        a -= c<<(nb*i)

bitsH = factorial(n).bit_length()+n+2
B = 1<<bitsH
V = [(-B)**d for d in range(n+1)]

@cache
def restrict_solve(size,rank,cyc,sources):
    # h[t] sums H_W(B) over actual cyclic W of size t spanning this flat.
    # A source is (size F, rank F, h_F, summed cyclic-span enumerator of G/F).
    counts = dict(entries(cyc))
    acc = [0]*(size+1)
    def add(t,d,v):
        assert d>0 and t in counts
        num = (v<<(bitsH*(d+1)))-v
        acc[t] += -num if d%2 else num
    for t,c in counts.items():
        add(t,t-rank,c)  # source empty
    for sizeF,rankF,hh,c in sources:
        for w,h in hh:
            for j,mult in entries(c*P[sizeF-w]):
                add(w+j,j-rank+rankF,h*mult)
    out = []
    for t,mult in counts.items():
        v,rem = divmod(acc[t],B-1)
        assert not rem
        h = mult*V[t-rank]-v
        out.append((t,h))
        for t2 in counts:
            if t2>t:
                add(t2,t2-t,h*comb(size-t,t2-t))
    return tuple(out)

def rank1cyc(k): return P[k]-1-k*Z

def rebuild(lhist,profiles):
    # A(F,G) counts spanning subsets; C(F,G) counts cyclic spanning subsets.
    # From A subtract C(F,J)*#bases(G/J)*z^(rk G-rk J) for every proper J.
    # Point closures contribute no nonempty cyclic sets in these simple N.
    al = {l:P[l]-1-l*Z for l in lhist}
    cl = {l:v-comb(l,2)*Z**2 for l,v in al.items()}
    hl = {l:restrict_solve(l,2,c,()) for l,c in cl.items()}
    at = P[n]-1-n*Z-sum(lhist[l]*v for l,v in al.items())
    ct_sub = 0
    sources = []
    pencils = defaultdict(Counter)
    nf = 1+sum(lhist[l]*sum(v for _,v in entries(c)) for l,c in cl.items())
    for (p,ls),mult in profiles.items():
        ap = P[p]-1-p*Z-sum(m0*al[l] for l,m0 in ls)
        cp = ap-coeff(ap,3)*Z**3-sum(m0*cl[l]*(p-l)*Z for l,m0 in ls)
        for l,m0 in ls:
            pencils[l][p] += mult*m0
        at -= mult*ap
        ct_sub += mult*cp*(n-p)*Z
        if cp:
            hp = restrict_solve(p,3,cp,tuple((l,2,hl[l],m0*rank1cyc(p-l))
                                for l,m0 in ls if hl[l] and rank1cyc(p-l)))
            sources.append((p,3,hp,mult*rank1cyc(n-p)))
        nf += mult*sum(v for _,v in entries(cp))
    for l,mult in lhist.items():
        alt = mult*(P[n-l]-1)-sum(v*(P[p-l]-1) for p,v in pencils[l].items())
        bases = coeff(alt,2)
        clt = alt-bases*Z**2-sum(v*rank1cyc(p-l)*(n-p)*Z for p,v in pencils[l].items())
        ct_sub += bases*cl[l]*Z**2
        if hl[l] and clt:
            sources.append((l,2,hl[l],clt))
    ct = at-coeff(at,4)*Z**4-ct_sub
    assert coeff(ct,n)==1
    nf += sum(v for _,v in entries(ct))
    last,h = restrict_solve(n,4,ct,tuple(sources))[-1]
    assert last==n
    out = []
    for _ in range(n-4):
        h,c = divmod(h,B)
        out.append(c)
    assert h==0 and out==out[::-1]
    restrict_solve.cache_clear()
    return tuple(out),nf

def gamma(H):
    d=len(H)-1; g=[]
    for i in range(d//2+1):
        g.append(H[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

def sturm(H):
    a=sp.Poly.from_list(list(H[::-1]),sp.Symbol("x"),domain=sp.ZZ)
    b=a.diff(); seq=[a,b]
    while b.degree()>0:
        k=a.degree()-b.degree()+1
        c=a.prem(b)
        if c.is_zero: break
        c=c.primitive()[1]
        if k%2==0 or b.LC()>0: c=-c
        seq.append(c); a,b=b,c
    def var(v):
        t=[p>0 for p in v if p!=0]
        return sum(x!=y for x,y in zip(t,t[1:]))
    return (seq[0].degree()-seq[-1].degree(),
            var([p.LC()*(-1)**p.degree() for p in seq]),
            var([p.TC() for p in seq]),var([p.LC() for p in seq]))

allg = {}
counts = Counter()
for kind in ["full",0,72]+list(range(1,72)):
    H,nf = rebuild(*construct(kind))
    g = gamma(H)
    if kind=="full": assert nf==1152920611240517670 and g[0]==313700
    if kind==0: assert nf==1152920611242629670 and g[0]==316748
    if kind==72: assert nf==1152920611242625710 and g[0]==316676
    if isinstance(kind,int) and kind not in (0,72):
        assert all(72*v==(72-kind)*u+kind*w for v,u,w in zip(g,allg[0],allg[72]))
    allg[kind] = g
    cert = sturm(H)
    counts[cert] += 1
    if kind in ("full",0,72) or kind%12==0:
        print("cut",kind,"actual flats",nf,"H square-free degree, variations",cert,flush=True)
    if cert[1]-cert[2]<cert[0]:
        print("STRICT DEFICIT",kind,"H ascending",H,flush=True)
        break
else:
    def evaluate(g,t):
        a,b=t.as_integer_ratio(); z=g[-1]; h=b.bit_length()-1
        for i,c in enumerate(reversed(g[:-1]),1):
            z=z*a+(c<<(h*i))
        return z
    out=[Q(0)]; end=[allg[k] for k in (0,72,"full")]
    for j in range(-65,8):
        for i in range(32,64):
            t=-Q(i,32)*Q(2)**j
            if len(out)==len(end[0])-1: break
            if all((-1)**len(out)*evaluate(g,t)>0 for g in end): out.append(t)
    assert len(out)==len(end[0])-1 and all(g[-1]>0 for g in end)
    assert all((-1)**i*evaluate(g,t)>0 for g in allg.values() for i,t in enumerate(out))
    print("ALL q=5,n=60:",dict(counts),"distinct Gamma:",len(set(allg.values())),
          "common Gamma separators (last is -infinity):",tuple(map(str,out)),flush=True)
```
