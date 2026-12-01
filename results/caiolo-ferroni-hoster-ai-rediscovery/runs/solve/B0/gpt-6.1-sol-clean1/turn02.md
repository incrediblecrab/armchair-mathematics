```python
import itertools, math, random, time
import numpy as np
import sympy as sp

x = sp.Symbol("x")
rng = random.Random(897651)

def uniform_table(r, n):
    ranks = list(range(r + 1))
    C = [[0]*(r+1) for _ in ranks]
    for i in ranks:
        for j in range(i+1):
            C[i][j] = 1 if i == j else math.comb(n if i == r else i, j)
    return ranks, C, ("U", r, n)

def gaussian(n, k, q):
    a=b=1
    for j in range(k):
        a *= q**(n-j)-1
        b *= q**(k-j)-1
    return a//b

def geometry_table(r, q):
    return list(range(r+1)), [
        [gaussian(i,j,q) if j<=i else 0 for j in range(r+1)]
        for i in range(r+1)
    ], ("PG", r, q)

def product_table(A, B):
    ra, ca, da = A
    rb, cb, db = B
    pairs = sorted(itertools.product(range(len(ra)), range(len(rb))),
                   key=lambda p: (ra[p[0]]+rb[p[1]], p))
    ranks = [ra[a]+rb[b] for a,b in pairs]
    C = [[ca[a][c]*cb[b][d] if j<=i else 0
          for j,(c,d) in enumerate(pairs)] for i,(a,b) in enumerate(pairs)]
    return ranks, C, ("sum", da, db)

def truncate_table(A, r):
    ranks, C, desc = A
    assert 1 <= r <= ranks[-1]
    if r == ranks[-1]:
        return A
    inds = [j for j,k in enumerate(ranks) if k < r] + [len(ranks)-1]
    return ([ranks[j] for j in inds[:-1]]+[r],
            [[C[i][j] for j in inds] for i in inds],
            ("trunc", r, desc))

def table_chow(A):
    ranks,C,desc=A
    F=[]
    for i,rank in enumerate(ranks):
        if rank==0:
            F.append([1])
            continue
        diff=[0]*(rank+2)
        for j in range(i):
            c=C[i][j]
            if not c:
                continue
            d=rank-ranks[j]
            a=c if d%2 else -c
            for k,v in enumerate(F[j]):
                v*=a
                diff[k]+=v
                diff[k+d+1]-=v
        p=[]; s=0
        for v in diff[:-1]:
            s+=v
            p.append(s)
        F.append(p)
    r=ranks[-1]
    h=[0]*(r+1)
    for j in range(len(ranks)):
        d=r-ranks[j]
        a=C[-1][j]*(-1 if d%2 else 1)
        for k,v in enumerate(F[j]):
            h[k+d]+=a*v
    assert h[-1]==0
    h.pop()
    assert h==h[::-1]
    return h

def gamma_of(h):
    d=len(h)-1
    rem=h[:]; g=[]
    for i in range(d//2+1):
        a=rem[i]; g.append(a)
        for j in range(d-2*i+1):
            rem[i+j]-=a*math.comb(d-2*i,j)
    assert not any(rem)
    return g

def suspicious(g):
    if len(g)<3:
        return False
    if len(g)==3:
        return g[1]**2 < 4*g[0]*g[2]
    # Scaling the variable avoids coefficient overflow and improves conditioning.
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    coeff=[float(a/g[0])*scale**j for j,a in enumerate(g)]
    roots=np.polynomial.polynomial.polyroots(coeff)
    return any(abs(z.imag)>1e-5*(1+abs(z.real)) or z.real>1e-8 for z in roots)

def exact_bad(g):
    p=sp.Poly.from_list(list(reversed(g)),x)
    real=sum(mult for interval,mult in sp.polys.polytools.intervals(p,eps=sp.Rational(1,10**8)))
    return real < p.degree(), real

start=time.time()
found=None; tested=0; numerical_false=0
families=[]
for r in [5,7,9,11,15,19,23]:
    for q in [2,3,7,101]:
        families.append(geometry_table(r,q))
for a,b in [(3,3),(4,4),(5,5),(6,6),(8,8),(10,10),(3,12)]:
    for n1,n2 in [(a+1,b+1),(2*a,2*b),(10*a,100*b),(a,1000*b)]:
        P=product_table(uniform_table(a,n1),uniform_table(b,n2))
        for r in range(5,a+b+1,2):
            families.append(truncate_table(P,r))
for A in families:
    h=table_chow(A); g=gamma_of(h); tested+=1
    if suspicious(g):
        bad,nreal=exact_bad(g)
        if bad:
            found=(A[2],h,g,nreal); break
        numerical_false+=1
print("Structured families",tested,"time",round(time.time()-start,2),"found",found,flush=True)

def random_table(depth=0):
    r=rng.randint(2,12)
    if depth>=2 or rng.random()<0.45:
        if rng.random()<0.18:
            return geometry_table(r,rng.choice([2,3,5,11]))
        return uniform_table(r,rng.choice([r,r+1,r+2,2*r,5*r,50*r,10000*r]))
    A=random_table(depth+1)
    B=random_table(depth+1)
    if len(A[0])*len(B[0])>230:
        return A
    P=product_table(A,B)
    R=P[0][-1]
    if R>25 or rng.random()<0.8:
        P=truncate_table(P,rng.randint(3,min(25,R)))
    return P

while found is None and time.time()-start<245:
    A=random_table()
    if A[0][-1]<5:
        continue
    h=table_chow(A); g=gamma_of(h); tested+=1
    if suspicious(g):
        bad,nreal=exact_bad(g)
        if bad:
            found=(A[2],h,g,nreal)
        else:
            numerical_false+=1
    if tested%500==0:
        print("progress",tested,"seconds",round(time.time()-start,1),flush=True)
print("FOUND",found)
print("TESTED",tested,"NUMERICAL_FALSE",numerical_false,"SECONDS",round(time.time()-start,2))
```

