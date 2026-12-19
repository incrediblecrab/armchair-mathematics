```python
from pathlib import Path
import sys
work = Path("/tmp/sevenhit_descent_o2pyxjs2")
sys.path.insert(0, str(work))
src = r'''
from descent import *
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from sympy import primerange, Poly, symbols

def local_basis(E,p):
    g=(len(E)-1)//2
    dim=g if p==0 else (3*g if p==2 else 2*g)
    B={}
    def add(V):
        assert reduce(xor,V)==0
        insert(B,sum(v<<(3*i) for i,v in enumerate(V)))
    for i,e in enumerate(E):
        V=[sc(e-f,p) if j!=i else 0 for j,f in enumerate(E)]
        V[i]=reduce(xor,V)
        add(V)
    if p and len(B)<dim:
        depth=0
        for e,f in combinations(E,2):
            z,k=e-f,0
            while z%p==0:
                z,k=z//p,k+1
            depth=max(depth,k)
        def candidates():
            yield from range(-12,33)
            for k in range(depth+4):
                t=p**k
                for e in E:
                    for u in range(1,max(9,2*p+1)):
                        if u%p:
                            yield e+t*u
                            yield e-t*u
        seen=set(E)
        for x in candidates():
            if x in seen:
                continue
            seen.add(x)
            V=[sc(x-e,p) for e in E]
            if reduce(xor,V)==0:
                add(V)
                if len(B)==dim:
                    break
    assert len(B)<=dim
    return B.values()

@lru_cache(None)
def primef(z):
    return tuple((int(p),int(n)) for p,n in factorint(abs(z)).items())

@lru_cache(None)
def squarefree(z):
    return (-1 if z<0 else 1)*prod(p for p,n in primef(z) if n%2)

def equations(E):
    S=sorted({2}.union(*(dict(primef(e-f)) for e,f in combinations(E,2))))
    G=[-1]+S
    m=len(E)-1
    rows={}
    for p in [0]+S:
        A=[sc(g,p) for g in G]
        for b in local_basis(E,p):
            v=[(b>>(3*j))&7 for j in range(m+1)]
            row=sum(hilb(a,v[j]^v[-1],p)<<(j*len(G)+i)
                    for j in range(m) for i,a in enumerate(A))
            insert(rows,row)
    assert m*len(G)-len(rows)>=m
    return G,rows

def classes(E):
    G,R=equations(E)
    m=len(E)-1
    n=m*len(G)
    basis=[]
    for i in range(n):
        if i not in R:
            x=1<<i
            for k in sorted(R):
                x |= ((R[k]&x).bit_count()%2)<<k
            assert all((r&x).bit_count()%2==0 for r in R.values())
            basis.append(x)
    els=[0]
    for b in basis:
        els += [b^x for x in els]
    def integer(bits):
        return prod(g for i,g in enumerate(G) if (bits>>i)&1)
    for x in els:
        bits=[(x>>(i*len(G)))&((1<<len(G))-1) for i in range(m)]
        yield tuple(integer(b) for b in bits+[reduce(xor,bits)])

def issq(x):
    x=F(x)
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

def normalize3(R):
    a,b,c=sorted(R)
    s=prod(p**(n//2) for p,n in primef(gcd(b-a,c-a)))
    return (0,(b-a)//s**2,(c-a)//s**2),a,s*s

@lru_cache(None)
def rank0(E):
    G,rows=equations(E)
    return 2*len(G)-len(rows)==2

X=symbols('X')
@lru_cache(None)
def torsion_x(E):
    # Mazur with full rational 2-torsion: Z/2 x Z/(2n), 1<=n<=4.
    out=set(map(F,E))
    level=out.copy()
    for _ in range(2):   # all halves, through order 8
        nxt=set()
        for x in level:
            if all(issq(x-e) for e in E):
                r=[F(isqrt((x-e).numerator),isqrt((x-e).denominator)) for e in E]
                for b,c in product((-1,1),repeat=2):
                    u,v,w=r[0],b*r[1],c*r[2]
                    nxt.add(x+u*v+v*w+w*u)
        level=nxt-out
        out.update(nxt)
    a=-sum(E)
    b=sum(u*v for u,v in combinations(E,2))
    c=-prod(E)
    psi=Poly(3*X**4+4*a*X**3+6*b*X**2+12*c*X+4*a*c-b*b,X)
    for z in psi.ground_roots():
        z=F(int(z.p),int(z.q))
        if issq(prod(z-e for e in E)):
            out.add(z)
            for e in E:
                out.add(e+F(prod(e-f for f in E if f!=e),z-e))
    assert all(issq(prod(z-e for e in E)) for z in out)
    return tuple(sorted(out))

goodprimes=list(primerange(3,110))
def good_sieve(E,ds):
    for p in goodprimes:
        if len(set(e%p for e in E))!=5:
            continue
        nonsq={i for i in range(1,p) if pow(i,(p-1)//2,p)!=1}
        patterns={0}    # reduction at infinity
        for t in range(p):
            signs=sum(((t-e)%p in nonsq)<<i for i,e in enumerate(E))
            roots=[i for i,e in enumerate(E) if (t-e)%p==0]
            if roots and signs.bit_count()%2:
                signs ^= 1<<roots[0]
            if signs.bit_count()%2==0:
                patterns.add(signs)
        ds=[d for d in ds if sum((a%p in nonsq)<<i for i,a in enumerate(d)) in patterns]
    return ds

def certify(H):
    E=quintic(H)
    c=-E[0]*H[1]
    ds=list(classes(E))
    keep=good_sieve(E,ds)
    missed=[]
    xs=set()
    used=Counter()
    for d in keep:
        options=[]
        for n in (3,4):
            for I in combinations(range(5),n):
                w=squarefree(prod(d[i] for i in I))
                R=[E[i] for i in I]
                if n==3:
                    A=w
                    roots=[w*r for r in R]
                else:
                    t=R[0]
                    A=w*prod(t-r for r in R[1:])
                    roots=[-A//(t-r) for r in R[1:]]
                L,a,k=normalize3(roots)
                options.append((max(L),L,a,k,I,A))
        for _,L,a,k,I,A in sorted(options):
            if not rank0(L):
                continue
            used[len(I)]+=1
            for v in torsion_x(L):
                u=a+k*v
                if len(I)==3:
                    x=F(u,A)
                elif u:
                    x=E[I[0]]+F(A,u)
                else:
                    continue
                if x and all(x!=e and issq(F(x-e,di)) for e,di in zip(E,d)):
                    xs.add(x)
            break
        else:
            missed.append(d)
    # T=0, all other finite branch points, and the two points at sextic
    # infinity are accounted for separately. x=0 is sextic infinity.
    Ts=tuple(sorted(F(c,x) for x in xs))
    assert all(issq(prod(t+h for h in H)) for t in Ts)
    return len(ds),len(keep),dict(used),missed,Ts
'''
(work/"cover.py").write_text(src)
from cover import *
from ast import literal_eval
screen=literal_eval((work/"screen.txt").read_text())
batch=[r for r in screen if r[2]<=1][:35]
out=[]
for H,cov,ub,_ in batch:
    n,k,used,miss,Ts=certify(H)
    assert n==2**(4+ub)
    out.append((H,cov,ub,n,k,used,miss,[str(t) for t in Ts]))
(work/"cover_batch.txt").write_text(repr(out))
print("H, coverage, rank bound, Selmer size, survive good-prime sieve, solved via cubic/quartic, unresolved cosets, nonbranch finite T found")
for H,cov,ub,n,k,used,miss,Ts in out:
    print(H,cov,ub,n,k,used,len(miss),Ts)
print("Complete point lists:",sum(not r[-2] for r in out),"of",len(out))
print("Distinct elliptic rank computations:",rank0.cache_info())
```
