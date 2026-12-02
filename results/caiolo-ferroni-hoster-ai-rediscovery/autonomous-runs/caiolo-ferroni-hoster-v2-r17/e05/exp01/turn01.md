```python
from itertools import product, combinations
from functools import cache
from fractions import Fraction as F
from math import comb

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return v

def gamma(h):
    n=len(h)-1
    g=[]
    for i in range(n//2+1):
        g.append(h[i]-sum(a*comb(n-2*j,i-j) for j,a in enumerate(g)))
    assert all(v==sum(a*comb(n-2*j,i-j) for j,a in enumerate(g)
                      if 0<=i-j<=n-2*j) for i,v in enumerate(h))
    return tuple(g)

@cache
def gaussian(n,k,q):
    if k==0 or k==n: return 1
    return gaussian(n-1,k-1,q)+q**k*gaussian(n-1,k,q)

@cache
def pgH(n,q):
    if not n: return (1,)
    h=[0]*n
    kernel=[1]
    for k in range(1,n+1):
        for j,v in enumerate(mul(kernel,pgH(n-k,q))):
            h[j]+=gaussian(n,k,q)*v
        kernel=mul(kernel,[-1,q**k])
    return tuple(h)

@cache
def G(n,q): return gamma(pgH(n,q))

def lines(q):
    def axb(a,x,b):
        if q!=4: return (a*x+b)%q
        z=(a if x&1 else 0)^((a<<1) if x&2 else 0)
        return (z^(7 if z&4 else 0))^b
    return ([sum(1<<(q*x+y) for y in range(q)) for x in range(q)]
            +[sum(1<<(q*x+axb(a,x,b)) for x in range(q))
              for a,b in product(range(q),repeat=2)])

def sig(mask,q,L):
    k=mask.bit_count()
    occ=[(mask&l).bit_count() for l in L]
    e=occ.count(0)
    return (q*q-k,e,e+occ.count(1),-int(k==0),
            2 if k==0 else 1 if k==1 else 1-k if max(occ)==k else 0)

def pattern_types(q):
    L=lines(q)
    if q<=4:
        masks=range(1<<(q*q))
    else:
        # q here is prime. Parabola subsets are caps.
        masks=({(1<<p)-1 for p in range(q+1)}
               |{(1<<(q*k))-1 for k in range(q+1)}
               |{sum(1<<(q*x+x*x%q) for x in range(k)) for k in range(q+1)})
    out={}
    for m in masks: out.setdefault(sig(m,q,L),m)
    return out

def corrected(r,q,sigs):
    g=list(G(r,q))
    def add(h,a,b=0):
        for i,v in enumerate(h):
            g[i]+=a*v
            if b: g[i+1]+=b*v
    m,e,b,c,d=q+1,1,1,0,0
    count=0
    for (M,E,B,C,J),n in sigs:
        m+=M*n; e+=E*n; b+=B*n; c+=C*n; d+=J*n
        count+=n
    assert count==(q-1)**(r-3)
    add(G(r-1,q),-m)
    add(G(r-2,q),e,-b)
    add(G(r-3,q),c,d)
    return tuple(g)

# Independent inversion on actual lattices; no correction formula or
# PG interval multiplicities enter this calculation.
@cache
def ambient(r,q):
    pts=[v for v in product(range(q),repeat=r) if next((a for a in v if a),0)==1]
    hyp={sum(1<<i for i,v in enumerate(pts) if sum(a*b for a,b in zip(u,v))%q==0)
         for u in pts}
    levels=[{(1<<len(pts))-1}]
    for k in range(r):
        levels.append({f&h for f in levels[-1] for h in hyp if f&h!=f})
    return pts,levels[::-1]

def direct(r,q,masks):
    pts,levels=ambient(r,q)
    patterns=dict(zip(product(range(1,q),repeat=r-3),masks,strict=True))
    def keep(v):
        u=v[:-2]
        if not any(u): return False
        if 0 in u: return True
        return bool(patterns[u[1:]]>>(q*v[-2]+v[-1])&1)
    ground=sum(1<<i for i,v in enumerate(pts) if keep(v))
    rk={}
    for k,level in enumerate(levels):
        for flat in level: rk.setdefault(flat&ground,k)
    flats=sorted(rk,key=rk.get)
    rank=[rk[f] for f in flats]
    assert rank[-1]==r
    below=[[i for i in range(j) if flats[i]&f==flats[i]] for j,f in enumerate(flats)]
    above=[[] for _ in flats]
    for j,row in enumerate(below):
        for i in row: above[i].append(j)
    H=[None]*len(flats); H[-1]=[1]
    for i in reversed(range(len(flats)-1)):
        mu={i:1}
        h=[0]*(r-rank[i])
        for j in above[i]:
            d=rank[j]-rank[i]
            chi=[0]*(d+1)
            for w in below[j]:
                if w in mu: chi[rank[w]-rank[i]]+=mu[w]
            mu[j]=chi[d]=-sum(chi)
            # chi currently holds chi^rev. Divide by x-1, then sign-twist.
            tail=0; red=[0]*d
            for k in range(d-1,-1,-1):
                tail+=chi[k+1]
                red[k]=(-1)**d*tail
            assert -tail==chi[0]
            for k,v in enumerate(mul(red,H[j])): h[k]+=v
        H[i]=h
    return tuple(rank.count(k) for k in range(r+1)),tuple(H[0])

for r,q,patterns in [(4,3,(0,7)),(4,3,(1,0b11001)),(4,3,(7,511)),
                     (5,2,(0,)),(5,2,(1,)),(5,2,(3,)),(5,2,(7,)),
                     (6,2,(3,))]:
    counts,h=direct(r,q,patterns)
    g=corrected(r,q,[(sig(m,q,lines(q)),1) for m in patterns])
    assert gamma(h)==g,(r,q,patterns,h,g)
    print("inversion",r,q,patterns,"flat counts",counts,"H*",h,"gamma",g,flush=True)

# For mixtures, normalizing a quadratic by its middle coefficient sends
# the whole family into the convex hull of (A/B,C/B) for pure patterns.
# Maximize 4uv exactly on the boundary; a maximum cannot be interior.
def hull(points):
    pts=sorted(set(points))
    def half(ps):
        h=[]
        for p in ps:
            while len(h)>=2:
                a,b=h[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]): break
                h.pop()
            h.append(p)
        return h
    return pts if len(pts)<2 else half(pts)[:-1]+half(pts[::-1])[:-1]

for q in (2,3,4,5,7,11,17,29,53,97):
    types=pattern_types(q); D=(q-1)**3
    data={}
    for s,mask in types.items():
        a,b,c=corrected(6,q,[(s,D)])
        assert min(a,b,c)>0
        data[F(a,b),F(c,b)]=(s,b,mask)
    poly=hull(data)
    best=(-1,None)
    for u,v in zip(poly,poly[1:]+poly[:1]):
        du,dv=v[0]-u[0],v[1]-u[1]
        lam=[F(0),F(1)]
        if du*dv<0:
            z=-(u[0]*dv+u[1]*du)/(2*du*dv)
            if 0<z<1: lam.append(z)
        for z in lam:
            value=4*(u[0]+z*du)*(u[1]+z*dv)
            if value>best[0]: best=(value,(u,v,z))
    R,(u,v,z)=best
    S,B,_=data[u]; T,C,_=data[v]
    # Convert normalized edge parameter to physical pattern multiplicity.
    n=D*z*B/((1-z)*C+z*B)
    near=[]
    for j in {int(n),min(D,int(n)+1)}:
        a,b,c=corrected(6,q,[(S,D-j),(T,j)])
        near.append((F(4*a*c,b*b),j,b*b-4*a*c))
    ri,j,disc=max(near)
    print("rank6",q,"types",len(types),"hull",len(poly),"R upper",R,
          "integer edge R",ri,"disc",disc,"signatures",S,T,"n_second",j,
          flush=True)
```
