```python
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, combinations, product
from math import comb

# External selector, with a TWO-dimensional intersection of the majority
# branches' parity-input spans. Classify embeddings by the column types of
# the two generating overlap masks. Retain the cases with actual spectral
# cancellations: the complete-flat obstruction does not cover these.
def shapes(d):
    for x in range(d+1):
        for y in range(d-x+1):
            for z in range(d-x-y+1):
                if (x>0)+(y>0)+(z>0)>=2:
                    yield (x,y,z)

def canonical(A,B,swap):
    images=[]
    for p in permutations(range(3)):
        u,v=tuple(A[i] for i in p),tuple(B[i] for i in p)
        images.append((u,v))
        if swap: images.append((v,u))
    return (A,B)==min(images)

def embedding(shape):
    cols=[j for j,c in enumerate(shape,1) for _ in range(c)]
    return [sum(1<<i for i,t in enumerate(cols) if (z&t).bit_count()%2)
            for z in range(4)]

@lru_cache(None)
def maj(d,k):
    return sum((-1)**i*comb(k,i)*comb(d-k,j)*(1 if 2*(i+j)<d else -1)
               for i in range(k+1) for j in range(d-k+1))

def put(B,x):
    while x:
        j=x.bit_length()-1
        if j not in B:
            B[j]=x
            return True
        x^=B[j]
    return False

@lru_cache(None)
def exclusive(d,used):
    return tuple(sorted(((abs(maj(d,u.bit_count())),u|(t<<d))
                         for u in range(1<<d) if u.bit_count()%2 and u not in used
                         for t in (0,1)),reverse=True))

@lru_cache(None)
def energy(d,used,init):
    B={}
    for x in init:
        if not put(B,x): return ()
    out=[0]
    for w,x in exclusive(d,used):
        if put(B,x):
            out.append(out[-1]+w*w)
    return tuple(out)

@lru_cache(None)
def inclusion(m,h):
    if m<=1: return Q(1)
    if m==2: return Q(1,2)   # selected singletons cannot be punctures
    if m%2:
        if not h: return Q(1)
        # If the all-ones word is absent, at most ONE pair-deletion word
        # can also be absent. A Hamilton cycle avoiding that pair gives
        # uniform deletion probability 2/m. For m=3 all deletions are
        # selected singletons, so the triangle itself is intact.
        return Q(m-2,m)
    return Q(m-h-1,m-h)  # uniform among surviving one-deletion words

@lru_cache(None)
def safe(e,f):
    return e+f<=1 and (1-e-f)**2>=4*e*f

def check(a,b,A,B,pol):
    U,V=embedding(A),embedding(B)
    common=tuple(z for z in range(1,4) if U[z].bit_count()%2 and V[z].bit_count()%2)
    assert len(common)<=2
    pts,holes=[],[]
    for z,t in product(common,(0,1)):
        f=Q(maj(a,U[z].bit_count()),2<<a)
        g=Q(maj(b,V[z].bit_count()),2<<b)
        if ((z&pol).bit_count()+t)%2: g=-g
        label=z|(t<<2)|8
        if f+g:
            pts.append((label,U[z]|(t<<a),V[z]|(t<<b),
                        abs(f*(f+g))/(abs(f)+abs(g)),abs(g*(f+g))/(abs(f)+abs(g))))
        else:
            holes.append(label)
    if not holes: return 'unpunctured',None
    assert len(holes)<=2
    usedA=tuple(sorted(U[z] for z in common))
    usedB=tuple(sorted(V[z] for z in common))
    n=a+b-1
    # In the homogenized span of either flat the last bit equals the parity
    # of the unselected local mask. Their intersection consists precisely
    # of overlap elements where the two parities agree, times the selector.
    interdim=1+(2 if all(u.bit_count()%2==v.bit_count()%2 for u,v in zip(U,V)) else 1)
    unionrank=(a+1)+(b+1)-interdim
    for s in range(len(pts)+1):
        for chosen in combinations(pts,s):
            span={0}
            for row in chosen: span|={x^row[0] for x in span}
            if len(span)!=1<<s: continue
            eu=energy(a,usedA,tuple(row[1] for row in chosen))
            ev=energy(b,usedB,tuple(row[2] for row in chosen))
            sharedA=sum((row[3]**2 for row in chosen),Q(0))
            sharedB=sum((row[4]**2 for row in chosen),Q(0))
            # Independent chosen points imply that the spans of the two
            # chosen lists intersect EXACTLY in the span of their shared
            # chosen points. A hole outside it cannot be charged twice.
            h0=sum(x in span for x in holes)
            allocations=[(i,j) for i in range(h0,len(holes)+1)
                         for j in range(h0,len(holes)+1) if i+j<=len(holes)+h0]
            for i,si in enumerate(eu):
                m=i+s
                e=sharedA+Q(si,(2<<a)**2)
                for j,sj in enumerate(ev):
                    l=j+s
                    if not 1<=i+j+s<=min(unionrank,n): continue
                    f=sharedB+Q(sj,(2<<b)**2)
                    for ha,hb in allocations:
                        if (ha and m<3) or (hb and l<3): continue
                        if (m==a+1 and ha!=len(holes)) or (l==b+1 and hb!=len(holes)): continue
                        if not safe(e/inclusion(m,ha),f/inclusion(l,hb)):
                            return 'unresolved',(s,m,l,ha,hb,e,f)
    return 'all real weights excluded',None

for a,b in [(3,7),(3,9),(5,5),(5,7),(7,7)]:
    cc=Counter()
    bad=[]
    for A,B in product(shapes(a),shapes(b)):
        if not canonical(A,B,a==b): continue
        for pol in range(4):
            status,record=check(a,b,A,B,pol)
            cc[status]+=1
            if record and len(bad)<4: bad.append((A,B,pol,record))
    print("branch arities",(a,b),"input dimension",a+b-1,dict(cc),
          "first unresolved geometries:",bad,flush=True)
```
