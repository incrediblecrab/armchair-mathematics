```python
# Structured families: finite geometries, uniform matroids, and paving matroids.
import time, math, random
import numpy as np
import sympy as sp

x = sp.Symbol("x")
def padd(a,b,scale=1):
    c = a[:] + [0]*max(0,len(b)-len(a))
    for j,v in enumerate(b): c[j] += scale*v
    return c
def pmul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b): c[i+j]+=u*v
    return c
def pinterval(a,d):
    return pmul(a,[1]*d)
def UHF(r,n):
    if r==0: return [1],[1]
    h=[math.comb(n-1,r-1)]+[0]*(r-1)
    f=h+[0]
    for j in range(r):
        coefficient=math.comb(n,j)*math.comb(n-j-1,r-j-1)
        a=[coefficient*v for v in eulerian(j)]
        if r-j-1:
            h=padd(h,[0]+pmul(a,[1]*(r-j-1)))
        f=padd(f,[0]+pmul(a,[1]*(r-j)))
    return h,f

def exact_bad(g):
    while len(g)>1 and not g[-1]: g=g[:-1]
    p=sp.Poly.from_list(list(reversed(g)),x)
    sq=p.sqf_part()
    real=sq.count_roots(-sp.oo,0)
    return real < sq.degree(), (sq.degree(), real)

def numerical_suspicion(g):
    if len(g)<3: return False
    if len(g)==3: return g[1]**2 < 4*g[0]*g[2]
    d=len(g)-1
    s=math.exp((math.log(g[0])-math.log(g[-1]))/d)
    logs=[math.log(c)+i*math.log(s) if c else -math.inf for i,c in enumerate(g)]
    m=max(logs)
    roots=np.polynomial.polynomial.polyroots([math.exp(t-m) for t in logs])
    return any(abs(z.imag)>1e-5*max(1,abs(z.real)) or z.real>1e-7 for z in roots)

def check(h,description):
    g=gamma_coefficients(h)
    if numerical_suspicion(g):
        bad,cert=exact_bad(g)
        if bad:
            print("EXACT COUNTEREXAMPLE FAMILY:",description,flush=True)
            print("H =",h,flush=True)
            print("gamma =",g,"distinct degree, nonpositive real roots =",cert,flush=True)
            return description,h,g
    return None

start=time.time()
found=None
tested=0
for q in [2,3,4,5,7,11,101]:
    Fs=[[1]]
    for r in range(1,31):
        gauss=[1]
        for j in range(1,r+1):
            gauss.append(gauss[-1]*(q**(r-j+1)-1)//(q**j-1))
        f=[0]*(r+1)
        h=[0]*r
        for j in range(r):
            term=gauss[j]*(-1)**(r-j+1)
            f=padd(f,pinterval(Fs[j],r-j+1),term)
            h=padd(h,pinterval(Fs[j],r-j),term)
        Fs.append(f)
        tested+=1
        found=check(h,("projective geometry",r,q))
        if found: break
    if found: break
print("Projective geometries done:",tested,"elapsed",round(time.time()-start,2),flush=True)

random.seed(903117)
paving_trials=0
while found is None and time.time()-start<225:
    r=random.randint(5,30)
    n=random.randint(r+1, min(65,3*r+10))
    h,_=UHF(r,n)
    blocks=[]
    universe=list(range(n))
    if random.random()<.35:
        k=random.randint(r,n-1)
        blocks.append(frozenset(random.sample(universe,k)))
    for unused in range(random.randint(5,90)):
        k=random.randint(r,min(n-1,r+random.randint(0,7)))
        B=frozenset(random.sample(universe,k))
        if all(len(B&A)<=r-2 for A in blocks):
            blocks.append(B)
    for B in blocks:
        _,fb=UHF(r-1,len(B))
        h=padd(h,fb)
        h=padd(h,boolean_augmented(r-1),-math.comb(len(B),r-1))
    paving_trials+=1
    found=check(h,("paving",r,n,[sorted(B) for B in blocks]))
print("Paving trials:",paving_trials,"total elapsed",round(time.time()-start,2))
print("FOUND:",found)
```
