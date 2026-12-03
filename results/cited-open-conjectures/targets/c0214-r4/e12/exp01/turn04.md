```python
from fractions import Fraction
from functools import lru_cache
from math import comb, lcm
from random import Random
from time import monotonic

@lru_cache(maxsize=256)
def weights(D):
    # Derivative at zero of sum_{u=0}^{t-1} f(u), deg(f)<D.
    den = lcm(*range(1,D+1))
    w = [0]*D
    acc = 0
    for t in range(D,0,-1):
        acc += (-1)**(t-1)*comb(D,t)*(den//t)
        w[t-1] = acc
    return den,w

@lru_cache(maxsize=1024)
def seq(a,m,D):
    # C(a+u,m), u=0,...,D-1
    assert a>=0 and m>=0
    i = max(0,m-a)
    if i>=D:
        return (0,)*D
    v = [0]*i+[comb(a+i,m)]
    for x in range(a+i+1,a+D):
        v.append(v[-1]*x//(x-m))
    return tuple(v)

def prepare(L,M,D):
    r,k = len(L),len(M)
    assert 0<k<r and L[1]==L[0]-1 and M[0]<=L[0]-2
    assert all(L[i+1]>=M[i] and L[i]>M[i] for i in range(k))
    # k frozen fixed-source rows and r-k-1 old free-source rows.
    # Their pivots occupy columns 1,...,r-1 (zero-based).
    g = [0]*r
    for i in range(r-2,-1,-1):
        if i<k:
            g[i+1] = -sum(comb(L[j]-M[i]+j-i-1,j-i-1)*g[j]
                          for j in range(i+2,r) if L[j]>=M[i])
        else:
            g[i+1] = (-1)**(i-k)-sum(comb(L[j]+j-i-2,j-i-1)*g[j]
                                     for j in range(i+2,r))
    tail = [0]*D
    for j in range(2,r):
        if g[j]:
            v = seq(L[j]-1+j-k,L[j]-1,D)
            tail = [x+g[j]*y for x,y in zip(tail,v)]
    return g[1],tail

def slope(b,k,e,h,prep):
    s = b+e
    D = 2*(s+h)-1
    G,tail = prep
    p = seq(s-1-k,s+h-1,D)
    if G:
        a = seq(s-2-k,s-3,D)
        c = seq(s-2-k,s+h-2,D)
        sig = (-1)**h
        q = (z+G*(x+sig*y) for z,x,y in zip(tail,a,c))
    else:
        q = iter(tail)
    # At t=0 there are d-1 old source rows for a d-minor. To first
    # order only one or two new rows can contribute: sums of m-row
    # minors are Pfaffians of pair sums (and a single sum for odd m),
    # and thus vanish to order at least ceil(m/2).
    # F contains the one-row term and the full antisymmetric two-row term.
    den,w = weights(D)
    P,Q,A = 0,1,0
    for x,y,v in zip(p,q,w):
        A += v*(x*Q-y*P)
        P += x
        Q += y
    return Fraction((-1)**(h+k)*A,den)

ref = [
    ((5,4,2,1),(2,),Fraction(1751936309562841891,603757618294750240350386677320)),
    ((8,7,5,4,2,1),(5,4,2),Fraction(547258286006294116,1568975389647541743015807483825)),
    ((9,8,7,5,4,2,1),(7,5,3,2),Fraction(6609573346212270871,37655409351541001832379379611800)),
    ((9,8,6,5,3,2,1),(6,4,3,1),Fraction(100861348663096717,583804796147922509029137668400)),
    ((17,16,13,12,10,8,6,4,3,1),(14,11,9,7,5,3),Fraction(763490159,166461355317816386976347115712725192106594280987457000))
]
for L,M,v in ref:
    e = 64 if L[0]==17 else 16
    D = 2*(L[0]+2*e)-1
    z = slope(L[0],len(M),e,e,prepare(L,M,D))
    print("path-pair contraction check",L[0],e,z==v,flush=True)
    assert z==v

arms = [(2,2),(2,31),(31,2),(7,27),(27,7),(16,16),(32,32),(48,48),
        (2,96),(96,2),(6,90),(90,6),(15,81),(81,15),(32,64),(64,32)]
rng = Random(7102611)
def sampled_core():
    b = rng.randint(15,80)
    r = rng.randint(7,min(b,40))
    k = rng.randint(1,r-2)
    L = (b,b-1)+tuple(sorted(rng.sample(range(1,b-1),r-2),reverse=True))
    M = []
    for i in range(k):
        hi = min(L[i+1],L[i]-1,M[-1]-1 if i else b-2)
        lo = k-i
        if rng.randrange(3)==0:
            lo = max(lo,hi-rng.randint(0,3))
        M.append(rng.randint(lo,hi))
    return L,tuple(M)

start = monotonic()
small = ratio_small = None
negative = []
zeros = 0
instances = cases = maxdiag = maxwidth = increases = 0
least_by_total = {}
seen = set()
while instances<2500 and monotonic()-start<155:
    L,M = sampled_core()
    if (L,M) in seen: continue
    seen.add((L,M))
    b,k = L[0],len(M)
    prep = prepare(L,M,2*(b+96)-1)
    vals = {}
    for e,h in arms:
        val = slope(b,k,e,h,prep)
        vals[e,h] = val
        cases += 1
        maxwidth = max(maxwidth,b+e+h)
        obj = (L,M,e,h)
        for_rank = (val,obj)
        small = min(small,for_rank) if small else for_rank
        ratio = (val*(b+e+h)*comb(b+e+h-1,k+h),obj)
        ratio_small = min(ratio_small,ratio) if ratio_small else ratio
        if val==0: zeros+=1
        if val<0:
            negative.append((obj,val))
            break
    if negative: break
    for e,h in vals:
        increases += sum(vals[e,h]<v for (f,j),v in vals.items()
                         if (e==f and h<j) or (h==j and e<f))
    instances += 1
    maxdiag = max(maxdiag,len(L)-k)
    if instances%500==0:
        print("progress",instances,"elapsed",round(monotonic()-start,1),flush=True)

print("cores",instances,"slopes",cases,"negative",negative,"zero",zeros,"increases",increases,
      "max width",maxwidth,"max diagonal cells",maxdiag,flush=True)
print("least slope and (core L,M,e,h)",small,flush=True)
print("least slope relative to 1/(width*binom(width-1,k+h))",ratio_small,flush=True)
```
