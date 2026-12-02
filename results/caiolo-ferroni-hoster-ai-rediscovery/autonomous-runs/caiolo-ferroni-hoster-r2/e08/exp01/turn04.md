```python
from functools import cache
from itertools import product, combinations_with_replacement
from collections import Counter
from fractions import Fraction as Q
from math import comb, prod

# Keep the point-incidence moment but drop the pair moment. The resulting
# (p,L,I) lie in the convex hull of just the all-0,1,2,q+1 line histograms.
# This lets us test the same endpoint interlacer uniformly in the field order.
@cache
def G(q,n,k):
    if k==0 or k==n: return 1
    return G(q,n-1,k-1)+q**k*G(q,n-1,k)

@cache
def edge(e,last=False):
    n=e-int(last)
    return tuple((-1)**(e+j+1)*comb(n-j,j) for j in range(n//2+1))

def add(f,g,c):
    for j,z in enumerate(g): f[j]+=c*z

def madd(f,g,h,c=1):
    for i,x in enumerate(g):
        for j,y in enumerate(h): f[i+j]+=c*x*y

@cache
def rem(q,b):
    cnt=Counter()
    for v in product(*(range(k+1) for k in b)):
        cnt[tuple(sorted(t for t in v if t))]+=prod(G(q,n,k) for n,k in zip(b,v))
    return [(v,sum(b)-sum(v),s) for v,s in cnt.items()]

@cache
def B(q,D,b):
    r=D+sum(b)
    ans=list(edge(r,True)); groups={}
    for v,Y,mult in rem(q,b):
        for h in range(D+1):
            e=D-h+Y
            if not 0<e<r: continue
            if e not in groups: groups[e]=[0]*((r-e-1)//2+1)
            add(groups[e],B(q,h,v),mult*G(q,D,h)*q**(h*Y))
    for e,g in groups.items(): madd(ans,edge(e),g)
    return tuple(ans)

@cache
def C(q,D,b):
    ans=list(B(q,D,b))
    for u in range(1,D+1): madd(ans,edge(u),B(q,D-u,b),-G(q,D,u))
    return tuple(ans)

@cache
def corners(q,d,b):
    c0,c1,c2,c3=[C(q,d-j,b) for j in range(4)]
    a=list(c0); madd(a,edge(3),c3)
    p,l,i=([0]*len(a) for _ in range(3))
    add(p,c1,1); madd(p,edge(2),c3)
    madd(l,edge(2),c2); madd(l,edge(2),c3)
    add(i,c2,1); add(i,c3,1)
    N=q*q+q+1; k=q+1
    # Always return k*Gamma, including for the separate, actual empty endpoint.
    return (tuple(k*x for x in c0),)+tuple(
        tuple(k*x+N*j*y+(k*N*(z+j*w) if j>=2 else 0)
              for x,y,z,w in zip(a,p,l,i)) for j in (0,1,2,q+1))

def ev(f,t):
    n,d=t.numerator,t.denominator
    a=f[-1]; h=1
    for v in f[-2::-1]:
        h*=d; a=h*v-n*a
    return a

@cache
def coeffs(res):
    return tuple(Q((res+i)*2**max(e,0),res*2**max(-e,0))
                 for e in range(-14,15) for i in range(res))

@cache
def mesh(q,res):
    return sorted({c*q**v for c in coeffs(res) for v in (0,1,2)})

def buckets(q,d,b,res):
    polys=corners(q,d,b); m=len(polys[0])-1
    if not all(min(f[0],f[-1])>0 for f in polys): return None
    j=0; prev=1; gaps={}
    for t in mesh(q,res):
        z=ev(polys[0],t)
        if not z: continue
        s=1 if z>0 else -1
        if s!=prev: j+=1; prev=s
        if 0<j<m and all(s*ev(f,t)>0 for f in polys[1:]): gaps[t]=j
    if j!=m: return None
    return gaps

def newton_positive(vals):
    # For every integer q >= Q0, binom(q-Q0,j) >= 0.
    if vals[0]<=0: return False
    while len(vals)>1:
        vals=[b-a for a,b in zip(vals,vals[1:])]
        if vals[0]<0: return False
    return True

Q0=32
large=2**32
small_prime_powers=(2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31)

def ray(r,d,b):
    m=(r-1)//2
    # Each chain count has q-degree <= binom(r,2): bound extension
    # multiplicities by all subspaces for every prime power. The four
    # scaled corner evaluations add at most 4+v*m to the degree.
    D=comb(r,2)+4
    def certify(j,v,c):
        degree=D+(v*m if v>=0 else 0)
        vals=[[] for _ in range(5)]
        for q in range(Q0,Q0+degree+1):
            for f,z in zip(corners(q,d,b),vals):
                if v==-1: z.append(f[0])
                elif v==-2: z.append(f[-1])
                else: z.append((-1)**j*ev(f,c*q**v))
        return all(newton_positive(z) for z in vals)
    if not all(certify(0,v,0) for v in (-1,-2)): return None,"ends"
    for res in (2,8,24):
        lo=buckets(Q0,d,b,res); hi=buckets(large,d,b,res)
        if lo is None or hi is None: continue
        answer=[]; last_v=0
        for j in range(1,m):
            opts=[]
            for v in range(last_v,3):
                good=[c for c in coeffs(res)
                      if lo.get(c*Q0**v)==hi.get(c*large**v)==j]
                if not good: continue
                mid=len(good)//2
                opts.extend((v,c) for i,c in sorted(enumerate(good),
                                                    key=lambda z:abs(z[0]-mid)))
            hit=next(((v,c) for v,c in opts if certify(j,v,c)),None)
            if hit is None: break
            answer.append(hit); last_v=hit[0]
        if len(answer)==m-1:
            assert all(v<=w and c*Q0**v<k*Q0**w
                       for (v,c),(w,k) in zip(answer,answer[1:]))
            return tuple(answer),None
    return None,"interior"

def small(r,d,b,q):
    for res in (2,8,24):
        g=buckets(q,d,b,res)
        if g is not None and len(set(g.values()))==(r-1)//2-1:
            return tuple(next(t for t,jj in g.items() if jj==j)
                         for j in range(1,(r-1)//2))
    return None

for r in (9,10,11,12):
    cnt=Counter(); fails=[]; shapes=Counter()
    for d in range(3,min(7,r-2)+1):
        for k in (2,3):
            for b in combinations_with_replacement(range(1,r-d),k):
                if sum(b)!=r-d: continue
                cnt["tuples"]+=1
                cert,why=ray(r,d,b)
                if cert is None:
                    cnt["ray not certified"]+=1; fails.append((d,b,why))
                else:
                    cnt["all integers q>=32"]+=1
                    shapes[tuple(v for v,c in cert)]+=1
                for q in small_prime_powers:
                    s=small(r,d,b,q)
                    if s is None:
                        cnt["small q not certified"]+=1; fails.append((d,b,q))
                    else: cnt["small field certificates"]+=1
                if (r,d,b)==(9,3,(1,2,3)):
                    print("sample ray: |t_j|=c*q^v; (v,c) =",cert,flush=True)
    print("r, counts, certified exponent patterns, unresolved:",r,dict(cnt),
          dict(shapes),fails[:12],flush=True)
```
