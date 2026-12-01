```python
from itertools import combinations_with_replacement, product
from functools import lru_cache
from collections import defaultdict, Counter
from fractions import Fraction
from math import comb, factorial, gcd
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
A = (1,2,4,8,5,9,6,10,7,11,15)
V = tuple(0 if not J else 2 if J.bit_count()==1 else
          3 if J.bit_count()==2 and J!=12 else 4 for J in range(16))
def perm(J,h):
    if h&1: J=(J&12)|((J&1)<<1)|((J&2)>>1)
    if h&2: J=(J&3)|((J&4)<<1)|((J&8)>>1)
    return J
P = [[A.index(perm(a,h)) for a in A] for h in range(4)]
def profiles(w):
    for i in range(6):
        for j in range(i,6):
            left=10-3*w-2*(i+j)
            if left<0: continue
            for L in combinations_with_replacement(range(11),left):
                v=[0]*11
                for a in L: v[a]+=1
                if min(v[:4]) and len(set(v[:4]))==4: continue
                if any([v[k] for k in P[h]]<v for h in
                       ((1,2,3) if i==j else (2,))): continue
                yield tuple(V[J]+w*min(3,J.bit_count())+i*min(2,(J&14).bit_count())
                            +j*min(2,(J&13).bit_count())+sum(c for a,c in zip(A,v) if a&J)
                            for J in range(16))

# Keep G as an exact polynomial in all four excess sizes, in their
# product binomial basis. This certifies whole rays, not a u-grid.
B=1<<128
Q=[1,1]
for h in range(2,15): Q.append(Q[-1]-B*Q[-2])
bits=lambda I: [b for b in range(4) if I>>b&1]
def unpack(z):
    a=[]
    for j in range(7):
        d=(z+B//2)%B-B//2
        a.append(d)
        z=(z-d)//B
    assert z==0
    return tuple(a)

def coefficients(f):
    transitions=defaultdict(list)
    for J in range(1,16):
        for I in range(J):
            if I&~J: continue
            R=J^I
            bs=bits(R)
            limits=[f[I|1<<b]-f[I] for b in bs]
            tests=[(tuple(bs.index(b) for b in bits(T)),f[I|T]-f[I])
                   for T in range(1,16) if not T&~R and T.bit_count()>=2]
            groups=defaultdict(list)
            for d in product(*(range(v) for v in limits)):
                if all(sum(d[t] for t in ix)<cap for ix,cap in tests):
                    groups[sum(d)].append(sum(k<<(4*b) for b,k in zip(bs,d)))
            if groups: transitions[J].append((I,groups))
    @lru_cache(None)
    def val(J,q,dual=False):
        if not J and q==0: return {0:1}
        out=defaultdict(int)
        for l in range(q):
            h=q-l
            a=(-1 if h%2==0 else 1)*comb(q,l)*Q[h-dual]
            for e,z in val(J,l).items(): out[e]+=a*z
        for I,groups in transitions[J]:
            for k,ds in groups.items():
                inner=defaultdict(int)
                for l in range(q+1):
                    h=f[J]-f[I]+q-k-l
                    assert h>0
                    a=(-1 if h%2==0 else 1)*comb(q,l)*Q[h-dual]
                    for e,z in val(I,k+l).items(): inner[e]+=a*z
                for d in ds:
                    for e,z in inner.items(): out[d|e]+=z
        return dict(out)
    C=val(15,0,True)
    val.cache_clear()
    # binom(n_b,d) = sum_e binom(s_b,d-e) binom(n_b-s_b,e).
    for b in range(4):
        sh=4*b
        s=f[1<<b]
        binoms=[comb(s,k) for k in range(s+1)]
        out=defaultdict(int)
        for e,z in C.items():
            for k in range(((e>>sh)&15)+1):
                out[e-(k<<sh)]+=z*binoms[k]
        C=out
    # Each shifted coefficient is a difference of order <=13 of
    # gamma coefficients on <=69 elements. Theorem 4.9 bounds each
    # specialization by the number of maximal flags, at most 69^14.
    assert 2**13*69**14<B//2
    return {e:unpack(z) for e,z in C.items() if z}

def signrow(z):
    n,d=z.numerator,z.denominator
    return tuple((-n)**j*d**(6-j) for j in range(7))
def propose(polys):
    lo=np.zeros(6)
    hi=np.full(6,np.inf)
    for g in polys:
        if g[0]<=0 or g[6]<=0: return None
        roots=np.roots(np.array(g[::-1],dtype=float)/max(g))
        if max(abs(roots.imag))>1.e-7 or max(roots.real)>=0: return None
        z=np.sort(-roots.real)
        lo=np.maximum(lo,z)
        hi=np.minimum(hi,z)
    if any(lo[:-1]>=hi[1:]): return None
    S=[]
    for a,b in zip(lo[:-1],hi[1:]):
        mid=(a*b)**0.5
        for den in (16,64,256,1024,16384,10**7):
            p=Fraction(float(mid)).limit_denominator(den)
            if a<p<b: break
        S.append(p)
    return tuple(S)
def cert(C,S):
    if S is None: return False
    rows=[tuple((-1)**i*v for v in signrow(z)) for i,z in enumerate(S,1)]
    for g in set(C.values()):
        if min(g[0],g[-1])<0: return False
        if any(sum(a*b for a,b in zip(g,row))<0 for row in rows): return False
    g=C[0]
    return (min(g[0],g[-1])>0 and
            all(sum(a*b for a,b in zip(g,row))>0 for row in rows))

def sturm(g):
    x=sp.Symbol("x")
    p=sp.Poly.from_list(list(g[::-1]),gens=x,domain=sp.QQ)
    def var(seq):
        s=[sp.sign(a) for a in seq if a]
        return sum(a!=b for a,b in zip(s,s[1:]))
    result=[]
    for q,m in p.sqf_list()[1]:
        chain=q.sturm()
        result.append((q.degree(),m,var([(-1)**a.degree()*a.LC() for a in chain]),
                       var([a.TC() for a in chain])))
    return result

def raystudy(f,C):
    E=[(tuple((key>>(4*b))&15 for b in range(4)),g) for key,g in C.items()]
    T=factorial(13)
    best=None
    closest=None
    negatives=0
    u=10**5
    for ray in product((-1,0,1,2),repeat=4):
        if 1 not in ray or 2 not in ray: continue
        lead=[0]*7
        deg=-1
        g=[0]*7
        vals=[0 if a<0 else u**a for a in ray]
        choose=[[comb(v,k) if v>=k else 0 for k in range(14)] for v in vals]
        for e,c in E:
            if any((a==-1 and k) or (a==0 and k>1) for a,k in zip(ray,e)): continue
            d=sum(max(a,0)*k for a,k in zip(ray,e))
            if d>=deg:
                if d>deg: lead=[0]*7; deg=d
                scale=T
                for a,k in zip(ray,e):
                    if a>0: scale//=factorial(k)
                for h in range(7): lead[h]+=scale*c[h]
            val=choose[0][e[0]]*choose[1][e[1]]*choose[2][e[2]]*choose[3][e[3]]
            for h in range(7): g[h]+=val*c[h]
        assert min(lead)>0 and min(g)>0
        for j in range(1,6):
            ratio=Fraction(lead[j]**2*comb(6,j-1)*comb(6,j+1),
                           lead[j-1]*lead[j+1]*comb(6,j)**2)
            negatives+=ratio<1
            if best is None or ratio<best[0]: best=(ratio,ray,j,deg)
        roots=np.roots([float(Fraction(a,max(g))) for a in reversed(g)])
        z=np.sort(-roots.real)
        gap=min((z[1:]-z[:-1])/(z[1:]+z[:-1])) if max(abs(roots.imag))<1.e-7 else -1
        if closest is None or gap<closest[0]: closest=(gap,ray,g)
    _,ray,g=closest
    answer=sturm(g)
    print("mixed linear/quadratic rays:",4**4-2*3**4+2**4,
          "negative Newton leading coefficients:",negatives,
          "minimum limiting ratio, ray, index, common degree:",best,
          "closest finite pair ray:",ray,"u:",u,"gamma Sturm:",answer,flush=True)
    if sum(m*(a-b) for d,m,a,b in answer)<6:
        H=[sum(g[j]*comb(13-2*j,i-j) for j in range(7) if j<=i<=13-j)
           for i in range(14)]
        print("finite witness f",f,"sizes",
              tuple(f[1<<b]+(u**a if a>=0 else 0) for b,a in enumerate(ray)),
              "H* ascending",H,"square-free Sturm H*",sturm(H),flush=True)

common=None
done=Counter()
passed=Counter()
terms=Counter()
changed=Counter()
first_failure=None
for w in (3,2,1,0):
    for f in profiles(w):
        if monotonic()-start>252: break
        C=coefficients(f)
        if common is None:
            common=propose(set(C.values()))
            print("initial profile",f,"proposed positive z separators",
                  tuple(map(str,common)) if common else None,flush=True)
            raystudy(f,C)
        good=cert(C,common)
        if not good:
            S=propose(set(C.values()))
            good=cert(C,S)
            if good: changed[w]+=1
        done[w]+=1
        terms[w]+=len(C)
        passed[w]+=int(good)
        if not good and first_failure is None:
            first_failure=f
            print("coefficient separator inconclusive, not a counterexample:",f,flush=True)
            raystudy(f,C)
    print("w",w,"tested",done[w],"all-size certificates",passed[w],
          "nonzero binomial coefficients",terms[w],"alternative separators",changed[w],
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>252: break
print("TOTAL",sum(done.values()),sum(passed.values()),"first inconclusive",first_failure)
```
