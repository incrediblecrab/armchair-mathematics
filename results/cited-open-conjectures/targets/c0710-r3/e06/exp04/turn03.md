```python
from math import gcd, isqrt, prod
from functools import lru_cache, reduce
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as F
from sympy import factorint, Poly, symbols

def offsets(h):
    return tuple(sorted((h[2]+s*d)//2 for d in h for s in (-1,1)))

shapes = [(a,b,c) for c in range(5,57)
          for a,b in combinations(range(1+(c%2==0),c,2),2)
          if reduce(gcd,offsets((a,b,c)))==1]

@lru_cache(None)
def primes(n):
    return tuple(map(int,factorint(abs(n))))

@lru_cache(None)
def qr(p):
    return {i*i%p for i in range(1,p)}

@lru_cache(120000)
def loc(a,p):
    assert a
    v=0
    while a%p==0:
        a//=p
        v^=1
    return v+2*((a%8)//2 if p==2 else int(a%p not in qr(p)))

def insert(B,v):
    while v:
        i=v.bit_length()-1
        if i not in B:
            B[i]=v
            return
        v^=B[i]

def parity(x):
    return x.bit_count()&1

miss=Counter()
def local_basis(r,p):
    # The split Kummer map is (x-r[0],x-r[1]) modulo squares.
    # Its local image has dimension 2 at odd p and 3 at 2.
    w=3 if p==2 else 2
    B={}
    for i,t in enumerate(r):
        vals=[t-s if t!=s else prod(t-k for k in r if k!=t) for s in r]
        insert(B,loc(vals[0],p) | loc(vals[1],p)<<w)
    def sample(n,den):
        vals=[n-den*t for t in r]
        if 0 not in vals:  # den is a square
            a,b,c=(loc(v,p) for v in vals)
            if a^b^c==0:
                insert(B,a | b<<w)
    if p==2 and len(B)<w:
        for n in (1,3,5,7):
            sample(n,4)
    if len(B)<w:
        # At a root explore each annulus through the last collision.
        dif=[abs(a-b) for a,b in combinations(r,2)]
        depth=0
        while any(x%p==0 for x in dif):
            dif=[x//p if x%p==0 else x for x in dif]
            depth+=1
        units=(1,3,5,7) if p==2 else range(1,p)
        for k in range(depth+5):
            scale=p**k
            for t in r:
                for u in units:
                    sample(t+u*scale,1)
                    if len(B)==w:
                        return B
    if len(B)!=w:
        miss[p]+=1
        return None  # omit this prime, never use a partial image as an upper bound
    return B

def descent(r):
    # At every other prime the three valuations are even. The first
    # coordinate is positive at the real place, since r[0] is smallest.
    ps=sorted({2}.union(*(primes(a-b) for a,b in combinations(r,2))))
    gens=[(1,-1)]+[(s,1) for s in ps]+[(1,s) for s in ps]
    eq={}
    for p in ps:
        B=local_basis(r,p)
        if B is None:
            continue
        w=3 if p==2 else 2
        cols=[loc(a,p) | loc(b,p)<<w for a,b in gens]
        ann={}
        for mask in range(1,1<<(2*w)):
            if not any(parity(mask&v) for v in B.values()):
                insert(ann,mask)
        for mask in ann.values():
            insert(eq,sum(parity(mask&v)<<j for j,v in enumerate(cols)))
    dim=len(gens)-len(eq)
    assert dim>=2
    return dim-2

def rt(n):
    n=F(n)
    if n<0:
        return None
    a,b=isqrt(n.numerator),isqrt(n.denominator)
    return F(a,b) if a*a==n.numerator and b*b==n.denominator else None

good=(7,11,13,17,19,23,29,31,37,41,43,47)
X=symbols('X')
def torsion_x(r):
    # Full rational 2-torsion: Mazur leaves only 2x2, 2x4, 2x6, 2x8.
    bound=0
    for p in good:
        if len({s%p for s in r})!=3:
            continue
        n=1+p+sum(0 if t==0 else 1 if t in qr(p) else -1
                  for x in range(p) for t in [prod(x-s for s in r)%p])
        bound=gcd(bound,n)
        if bound==4:
            break
    xs=set(map(F,r))
    if bound%8==0:
        last=set(xs)
        for _ in range(2):
            new=set()
            for u in last:
                a=[rt(u-s) for s in r]
                if None in a:
                    continue
                for sb,sc in product((-1,1),repeat=2):
                    b,c=sb*a[1],sc*a[2]
                    new.add(u+a[0]*b+a[0]*c+b*c)
            last=new-xs
            xs|=new
    if bound%3==0:
        A=-sum(r)
        B=sum(a*b for a,b in combinations(r,2))
        C=-prod(r)
        div=Poly(3*X**4+4*A*X**3+6*B*X**2+12*C*X+4*A*C-B*B,X)
        for root in div.ground_roots():
            u=F(int(root.p),int(root.q))
            if rt(prod(u-s for s in r)) is not None:
                xs.add(u)
                for s in r:
                    xs.add(s+prod(s-t for t in r if s!=t)/(u-s))
    assert all(rt(prod(u-s for s in r)) is not None for u in xs)
    card=4+2*(len(xs)-3)
    assert card in (4,8,12,16) and bound%card==0
    return xs,card

def sq(n):
    return n>=0 and isqrt(n)**2==n

rank=Counter()
types=Counter()
coverage=Counter()
lifts=[]
examples={}
for h in shapes:
    a,b,c=h
    e=tuple(t*t for t in h)
    D=prod(e)
    f=tuple(sorted(-D//t for t in e))
    zero=[]
    slopes=None
    for label,r in [('U',e),('Z',f)]:
        if label=='Z' and a+b!=c and a*a+b*b!=c*c:
            rank[label,'R infinite']+=1
            continue
        ub=descent(r)
        rank[label,ub]+=1
        if ub:
            continue
        zero.append(label)
        xs,n=torsion_x(r)
        zs=set()
        for x in xs:
            if label=='Z' and x==0:
                continue
            z=rt(x if label=='U' else -D/x)
            if z is not None and z>c:
                zs.add(z)
        real=set()
        for z in zs:
            slope=2/(z-c)
            u,v=slope.as_integer_ratio()
            if all(sq(v*v+i*u*v) for i in offsets(h)):
                real.add(slope)
        if slopes is not None:
            assert real==slopes
        slopes=real
        types[label,n,len(zs),len(real)]+=1
        examples.setdefault((label,n),(h,r,sorted(xs),sorted(zs),sorted(real)))
    if zero:
        key=''.join(zero)
        coverage[key,'shapes']+=1
        coverage[key,'distinct placements including dilations']+=sum(57-k*c for k in range(1,57//c+1) if k*c<=56)
        for slope in slopes:
            for k in range(1,56//c+1):
                u,v=(slope/k).as_integer_ratio()
                A,q=v*v,u*v
                hits=[i for i in range(k*c-56,57) if sq(A+i*q)]
                counts=[sum(s<=i<s+57 for i in hits) for s in range(k*c-56,1)]
                lifts.append((h,k,A,q,counts))
print("primitive shapes",len(shapes),"rank upper bounds or infinite-order witness",dict(rank))
print("local images omitted, not used to exclude",dict(miss))
print("certified (quotient,torsion order,#z>c,#actual slopes):",dict(types))
print("nonoverlap by quotient, NOT survivor-weighted:",dict(coverage))
print("representatives with all finite torsion x, z>c, slopes:")
for k,v in sorted(examples.items()):
    print(k,v)
print("complete nonempty slope lists on settled shapes; (h,dilation,A,q,counts in start order):",lifts)
```
