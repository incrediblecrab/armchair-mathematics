```python
from itertools import combinations, product
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction as F
from math import gcd, isqrt, prod
from sympy import factorint, Poly, symbols, primerange

sym=[0,0,0,2,2,6,2,10,8,22,10,56,0,52,10,132,162,358,32,686,648,1282,10,1356,2080,4422,162,11410,8704,25536,8192,49496,10912,262,10248,72450,8226,230882,133634,721200,524288,377644,139296,270772,163970,155648,2621440,2571662,8388640,16916028,10616970,1050630,35651624,43715024,133120,142611096,176718338]
other=[(0,5,8,9),(0,7,15,16),(0,9,24,25),(0,11,35,36),(0,13,48,49),(0,16,21,25),(0,24,45,49),(0,27,32,35),(0,33,40,49)]
targets=[(0,16,17,18,25,50),(0,18,25,26,27,50)]
def bits(m):
    while m:
        v=m&-m; yield v.bit_length()-1; m-=v
def mask(s): return sum(1<<x for x in s)
def rev(s): return tuple(s[-1]-x for x in reversed(s))
def place(s):
    for g in range(1,56//s[-1]+1):
        for a in range(57-g*s[-1]):
            yield tuple(a+g*i for i in s)
def norm(s):
    g=gcd(*(i-s[0] for i in s))
    return tuple((i-s[0])//g for i in s)
def square(n): return n>=0 and isqrt(n)**2==n
def fsqrt(z):
    z=F(z)
    if square(z.numerator) and square(z.denominator):
        return F(isqrt(z.numerator),isqrt(z.denominator))

tab=[0]*57**3
for b in other+[(0,i,k-i,k) for k,m in enumerate(sym) for i in bits(m)]:
    for s in place(b):
        for j in range(4):
            x,y,z=s[:j]+s[j+1:]
            for p,q,r in ((x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)):
                tab[(p*57+q)*57+r]|=1<<s[j]
def complete(s):
    m=mask(s); rem=((1<<57)-1)^m
    for x,y,z in combinations(s,3): rem&=~tab[(x*57+y)*57+z]
    def visit(cur,chosen,pairs,free,need):
        if need==1:
            for x in bits(free): yield cur|(1<<x)
            return
        while free.bit_count()>=need:
            v=free&-free; free-=v; x=v.bit_length()-1
            ban=0
            for addr in pairs: ban|=tab[addr+x]
            avail=free&~ban
            if avail.bit_count()>=need-1:
                yield from visit(cur|v,chosen+(x,),pairs+tuple((y*57+x)*57 for y in chosen),avail,need-1)
    yield from visit(m,s,tuple((x*57+y)*57 for x,y in combinations(s,2)),rem,7)
surv={}
for idx,s in enumerate(targets):
    for ori,b in enumerate((s,rev(s))):
        for v in place(b):
            for m in complete(v): surv[m]=2*idx+ori
assert len(surv)==84
for bad in other:
    b=rev(bad); t0=-1 if b==(0,3,8,35) else 0
    for v in place(b):
        t=v[0]+v[-1].__class__((v[-1]-v[0])//b[-1])*t0
        c=next(x-t for x in v if x!=t)
        badmask=mask(x for x in range(57) if not square(c*(x-t)))
        m0=mask(v)
        surv={m:key for m,key in surv.items() if not (m&m0==m0 and m&badmask)}
assert len(surv)==72

# Intersect the actual remaining 13-sets with the symmetric six-shape
# strategy. Only quotient curves that occur in one of these sets are needed.
def symseeds(m):
    pairs=defaultdict(list)
    for x,y in combinations(bits(m),2): pairs[x+y].append((x,y))
    return {norm(tuple(sorted(v for p in triple for v in p)))
            for ps in pairs.values() for triple in combinations(ps,3)}
subs={m:symseeds(m) for m in surv}
shapes=sorted(set().union(*subs.values()))
print("72 survivors by number of symmetric six-subshapes:",
      sorted(Counter(map(len,subs.values())).items()),"distinct shapes:",len(shapes),flush=True)

def insert(b,v):
    while v:
        k=v.bit_length()-1
        if k not in b: b[k]=v; return
        v^=b[k]
def lc(n,p):
    assert n
    if not p: return int(n<0)
    v=0
    while n%p==0: n//=p; v^=1
    if p==2: return v|{1:0,3:6,5:4,7:2}[n%8]
    return v|2*int(pow(n%p,(p-1)//2,p)!=1)
@lru_cache(None)
def seldim(roots):
    ps=tuple(sorted(map(int,factorint(abs(2*prod(x-y for x,y in combinations(roots,2)))))))
    gs=(-1,)+ps; n=len(gs); eq={}
    for p in (0,)+ps:
        k=1 if not p else 3 if p==2 else 2
        loc={}
        def sample(x):
            d=[x-r for r in roots]
            if 0 in d: d[d.index(0)]=prod(t for t in d if t)
            elif lc(prod(d),p): return
            insert(loc,lc(d[0],p)|(lc(d[1],p)<<k))
        for r in roots: sample(r)
        if p:
            a=1
            for j in range(24):
                if len(loc)==k: break
                for r in roots:
                    for u in (range(1,32,2) if p==2 else range(1,p)):
                        sample(r+a*u)
                        if len(loc)==k: break
                    if len(loc)==k: break
                a*=p
        assert len(loc)==k,(roots,p,loc)
        codes=[lc(g,p) for g in gs]
        for c in range(1,1<<(2*k)):
            if any((v&c).bit_count()%2 for v in loc.values()): continue
            row=sum(((v&c).bit_count()%2)<<j for j,v in enumerate(codes))
            row|=sum((((v<<k)&c).bit_count()%2)<<(j+n) for j,v in enumerate(codes))
            insert(eq,row)
    return 2*n-len(eq)

def add(P,Q,R):
    if P is None: return Q
    if Q is None: return P
    x,y=P; w,v=Q
    if x==w and y==-v: return None
    t=(sum((x-r)*(x-s) for r,s in combinations(R,2))/(2*y) if x==w else (v-y)/(w-x))
    xx=t*t+sum(R)-x-w
    return xx,t*(x-xx)-y
X=symbols('X')
@lru_cache(None)
def torsion(R):
    two={None,*[(F(r),F(0)) for r in R]}
    tor=set(two)
    for P in list(two-{None}):
        x,y=P
        rs=[fsqrt(x-r) for r in R]
        if None in rs: continue
        for sign in product((-1,1),repeat=3):
            u=[a*b for a,b in zip(rs,sign)]
            if prod(u)!=-y: continue
            b=sum(a*c for a,c in combinations(u,2))
            W=x+b,-y-sum(u)*b
            assert add(W,W,R)==P
            tor.add(W)
    for P in list(tor-two):
        x,y=P
        rs=[fsqrt(x-r) for r in R]
        if None in rs: continue
        for sign in product((-1,1),repeat=3):
            u=[a*b for a,b in zip(rs,sign)]
            if prod(u)!=-y: continue
            b=sum(a*c for a,c in combinations(u,2))
            W=x+b,-y-sum(u)*b
            assert add(W,W,R)==P
            tor.add(W)
    if tor==two:
        f=Poly(prod(X-r for r in R),X)
        psi=f.diff()**2-4*f*Poly(3*X-sum(R),X)
        for xx in psi.ground_roots():
            x=F(int(xx.p),int(xx.q)); y=fsqrt(prod(x-r for r in R))
            if y:
                for s in (-y,y):
                    P=(x,s)
                    assert add(add(P,P,R),P,R) is None
                    tor.update(add(P,Q,R) for Q in two)
    assert len(tor) in (4,8,12,16)
    return tor

def old_symmetric_cut(s):
    w=[s[-1]-2*i for i in s[:3]]
    g=gcd(*w); rr=tuple(sorted((x//g)**2 for x in w)); S=prod(rr)
    for flip,R in enumerate((rr,tuple(sorted(-S//r for r in rr)))):
        if seldim(R)!=2: continue
        for P in torsion(R):
            if P is None or (flip and not P[0]): continue
            z=-S/P[0] if flip else P[0]
            # With zero included a 57-term window has at most 8 hits;
            # only all-positive seeds can be in a counterexample.
            if z<=max(rr): continue
            u=fsqrt(z)
            if u is None: continue
            t=(s[-1]-g*u)/2
            v=[t.denominator*i-t.numerator for i in s]
            if all(square(v[0]*i) for i in v): return False
        return True
    return False
cuts={s for s in shapes if old_symmetric_cut(s)}
left={m:k for m,k in surv.items() if not (subs[m]&cuts)}
print("Rank-zero symmetric cuts present:",len(cuts),"surviving 13-sets:",len(left),
      "by oriented reciprocal target:",sorted(Counter(left.values()).items()))
print("Cuts covering most of the 72:", sorted(((sum(s in v for v in subs.values()),s) for s in cuts),reverse=True)[:10])
for m,k in sorted(left.items()):
    print("remaining",k,tuple(bits(m)))
```
