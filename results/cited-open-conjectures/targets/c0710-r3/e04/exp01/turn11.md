```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt
import sympy as sp

# On the split covers, test for two independent maps to the SAME
# rank-at-most-one curve. Use all six pairs of quadratic factors,
# not just the four mixed rank-zero projections tested previously.
models=[
(0,10,11,12,23,26,30,37,41,45,48,50,51),
(0,2,5,11,19,23,26,36,45,48,54,55,56),
(0,4,5,14,22,27,30,36,48,50,53,55,56),
(0,3,10,13,25,29,33,36,44,50,54,55,56),
(0,4,5,13,21,28,32,33,43,47,51,53,56),
(0,3,5,15,22,26,29,35,49,51,54,55,56),
(0,2,10,16,19,29,32,36,44,51,54,55,56),
(0,3,5,7,22,25,26,27,41,49,51,55,56),
(0,3,5,10,19,25,26,29,44,48,54,55,56),
(0,1,2,15,19,22,25,35,44,48,51,54,56),
(0,1,3,9,20,22,27,31,40,44,46,53,56),
(0,8,11,12,22,25,32,41,45,48,50,51,55)]
def canon(I):
    a=I[0]; g=gcd(*(j-a for j in I))
    J=tuple((j-a)//g for j in I)
    return min(J,tuple(J[-1]-j for j in J[::-1]))
def sq(n): return n>=0 and isqrt(n)**2==n
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def sc(n):
    assert n
    s=1 if n>0 else -1
    for p,e in fac(n):
        if e%2: s*=p
    return s
@lru_cache(None)
def ds(n):
    D=[1]
    for p,_ in fac(n): D += [p*d for d in D]
    return tuple(s*d for d in D for s in (1,-1))
def split_bases(I):
    for base in combinations(I,3):
        if all(any(sq((z-x)*(z-y)) for x,y in combinations(base,2))
               for z in set(I)-set(base)):
            yield base
T=sp.Symbol("T")
@lru_cache(None)
def factors(v,w,z):
    poly=sp.Poly((v*T*T-w)**2+4*z*T*(T-1)*(w-v*T),T)
    c,fs=sp.factor_list(poly)
    Q=[tuple(map(int,f.all_coeffs())) for f,e in fs]
    assert all(e==1 for f,e in fs)
    def mul(f,g): return f[0]*g[0],f[0]*g[1]+f[1]*g[0],f[1]*g[1]
    G=[Q] if len(Q)==2 else [(mul(Q[0],Q[j]),mul(*[Q[k] for k in (1,2,3) if j!=k]))
                              for j in (1,2,3)]
    result=[]
    for f,g in G:
        a,b,d=f; h,j,k=g
        R=(a*k-d*h)**2-(a*j-b*h)*(b*k-d*j)
        assert R
        result.append((int(c),f,g,R))
    return result
def charts(I):
    for b in split_bases(I):
        i,j,k=b; l,r=sorted(set(I)-set(b))
        for U,V in product(factors(j-i,k-i,l-i),factors(j-i,k-i,r-i)):
            yield b,U,V
def disc(f): return f[1]**2-4*f[0]*f[2]
@lru_cache(None)
def coords(f,g,d):
    a,b,c=f; h,j,k=g
    A=-2*d*(b*j-2*a*k-2*c*h); B=d*d*disc(f)*disc(g)
    D=A*A-4*B
    assert D and B
    roots=[0]
    if sq(D): roots += [(-A+s*isqrt(D))//2 for s in (-1,1)]
    variants=[]
    for r in roots:
        aa=A+3*r; bb=B+2*A*r+3*r*r; G=1
        for p,e in fac(bb):
            while e>=4 and aa%(G*G*p*p)==0:
                e-=4; G*=p
        variants.append(((aa//G**2,bb//G**4),r,G,d*disc(g)))
    return min(variants)
@lru_cache(None)
def residues(M): return frozenset(x*x%M for x in range(M))
@lru_cache(None)
def qcharts(p,M):
    return (tuple((x*x%M,pow(x,4,M)) for x in range(M)),
            tuple((x*x%M,pow(x,4,M)) for x in range(0,M,p)))
@lru_cache(None)
def allowed(p,M,d,A,c):
    a,b=qcharts(p,M); R=residues(M)
    return (any((d*y+A*x+c)%M in R for x,y in a) or
            any((c*y+A*x+d)%M in R for x,y in b))
@lru_cache(None)
def alpha(A,B):
    mods=[]
    for p,_ in fac(2*B*(A*A-4*B)):
        M=p
        while M<=512:
            mods.append((M,p)); M*=p
    mods.sort()
    R=[]
    for d in ds(B):
        c=B//d
        if sq(d) or sq(c): R.append(d); continue
        if d<0 and c<0 and (A<=0 or A*A<4*B): continue
        if all(allowed(p,M,d%M,A%M,c%M) for M,p in mods): R.append(d)
    return tuple(sorted(R))
@lru_cache(None)
def rank_prod(E):
    A,B=E
    return len(alpha(A,B))*len(alpha(-2*A,A*A-4*B))
def cover(U,V,pair,include_single):
    q=(U[1],U[2],V[1],V[2])
    s=(pair[0],sc(U[0]*pair[0]),pair[1],sc(V[0]*pair[1]))
    grouped=defaultdict(list)
    for i,j in combinations(range(4),2):
        E,r,G,c=coords(q[i],q[j],sc(s[i]*s[j]))
        grouped[E].append((i,j,r,G,c))
    # Distinct pairs correspond to different branch sets on the t-line.
    # Their elliptic maps cannot agree up to sign and torsion: negating
    # a single radical in their symmetric difference distinguishes them.
    for E,ls in sorted(grouped.items()):
        if len(ls)>=2 and rank_prod(E)<=8:
            return ("twin",E,tuple(ls[:2]),rank_prod(E))
    if include_single:
        for E,ls in sorted(grouped.items()):
            if rank_prod(E)==4: return ("zero",E,tuple(ls[:1]),4)
    return None

@lru_cache(None)
def side(U,p,M):
    c,f,g,res=U
    S=[(d,sc(c*d)) for d in ds(c*res)]
    R=residues(M)
    def val(h,u,v): return ((h[0]*u+h[1]*v)*u+h[2]*v*v)%M
    out=[]
    for u,v in [(z,1) for z in range(M)]+[(1,z) for z in range(0,M,p)]:
        a,b=val(f,u,v),val(g,u,v)
        out.append(tuple(d for d,e in S if d*a%M in R and e*b%M in R))
    return out
def local_pairs(U,V):
    S=set(product(ds(U[0]*U[3]),ds(V[0]*V[3])))
    for p,M in ((2,256),(3,243),(5,125),(7,49),(11,121),(13,169),(17,17),(19,19),(23,23),(29,29),(31,31)):
        G=set()
        for a,b in zip(side(U,p,M),side(V,p,M)): G.update(product(a,b))
        S &= G
    return sorted(S)

known={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
       (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18),
       (0,4,7,10,14),(0,1,2,4,8),(0,2,3,4,8),(0,3,4,6,12),(0,5,6,7,12),
       (0,5,7,9,14),(0,1,3,7,15),(0,3,8,13,16),(0,7,9,11,18)}
short4={(0,1,4,9),(0,1,9,16)}
for u,vs in {1:(2,3,4,5,6,8,9,13,15,16),2:(3,7,11,13,15),3:(4,5,7,8,11),
             4:(5,7,9),5:(6,8,11,12,13),6:(11,),7:(8,9),8:(9,)}.items():
    short4.update((0,u,v,u+v) for v in vs)
incidence=defaultdict(set)
for idx,P in enumerate(models):
    for J in combinations(P,5): incidence[canon(J)].add(idx)
short={canon((0,*c)) for c in combinations(range(1,19),4)}
todo=sorted((I for I in (short|incidence.keys())-known
             if not any(canon(J) in short4 for J in combinations(I,4))
             and next(split_bases(I),None)),key=lambda I:(I not in incidence,I[-1],I))
stats=Counter(); full=[]; partial=[]
for I in todo:
    for base,U,V in charts(I):
        stats["charts"]+=1
        mandatory=(sc(U[1][0]),sc(V[1][0]))
        # Cheaply skip wholly unrelated generic quotients before descent.
        q=(U[1],U[2],V[1],V[2])
        s=(mandatory[0],sc(U[0]*mandatory[0]),mandatory[1],sc(V[0]*mandatory[1]))
        es=[coords(q[i],q[j],sc(s[i]*s[j]))[0] for i,j in combinations(range(4),2)]
        if len(set(es))==len(es): continue
        stats["equal models on constant twist"]+=1
        c=cover(U,V,mandatory,False)
        if c is None: continue
        stats["rank <=1 twins on constant twist"]+=1
        pairs=local_pairs(U,V)
        assert mandatory in pairs
        certs=[cover(U,V,tw,True) for tw in pairs]
        missing=[tw for tw,cert in zip(pairs,certs) if cert is None]
        if not missing:
            full.append((I,base,U,V,tuple(zip(pairs,certs))))
            print("ALL TWISTS TARGETABLE",I,base,"patterns",sorted(incidence.get(I,())),
                  "twists",len(pairs),"map types",Counter(z[0] for z in certs),flush=True)
            break
        partial.append((len(missing),I,base,missing,c))
print("split-cover five classes surveyed",len(todo),"chart counts",dict(stats))
print("all-twist targets",len(full),"partial charts",len(partial))
if full:
    best=min(full,key=lambda x:(x[0] not in incidence,x[0][-1],x[0]))
    print("first target: I,base,factors,twists with common models and (i,j,r,G,c) for x=(c*fi/fj-r)/G^2",best)
else:
    print("closest partial targets",sorted(partial)[:6])
print("These are map and rank certificates only; no new SAT cuts without exhausting rational parameters.")
```
