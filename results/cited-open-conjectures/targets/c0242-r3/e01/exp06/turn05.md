```python
from fractions import Fraction
from itertools import combinations
from math import prod
from time import monotonic
import numpy as np
import sympy as sp

# Close the gaps between sampled offsets for the smallest weighted fingerprints.
# Also bound the density of offsets left open on the entire positive half-line.
s = 6
N = 1 << 22
start = monotonic()
weights = [(1 << (j+1))-1 for j in range(s)]
templates = []
for h,k in combinations(range(1,1 << s),2):
    if not h < k < (h^k):
        continue
    if max(z.bit_count() for z in (h,k,h^k)) > s-4:
        continue
    S = sorted(sum(t for j,t in enumerate(weights) if b>>j&1)
               for b in range(1<<s)
               if not ((b&h).bit_count()%2 or (b&k).bit_count()%2))
    templates.append((S[-1],h,k,tuple(S)))
templates.sort()
assert len(templates)==35
W = max(z[0] for z in templates)
rows = [np.array(S,dtype=np.intp) for _,_,_,S in templates]
all_a = np.arange(1,N+1,dtype=np.int32)
alive = [all_a]*len(rows)
density = [Fraction(1)]*len(rows)

# y=m-a, D=2a+1, H=-y-D mod p. T[i,H] is (-1)^i B_i
# up to a nonzero common scale, except that terms i<=H vanish if H<w.
def prepare(p):
    assert p>2*W and p*p*max(map(len,rows))<2**31
    H = np.arange(p,dtype=np.int32)
    num = np.ones((W+1,p),dtype=np.int32)
    den = num.copy()
    inv = np.array([1]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int32)
    for i in range(W):
        num[i+1] = num[i]*((-H-i)%p)%p
        den[i+1] = -den[i]*inv[(i-H)%p]%p
    return np.concatenate((num,num),axis=1),den

def table(D,p,pre):
    num,den = pre
    return (num[:,D:D+p]*den)%p

def common(T,Tpole,ii,w,D,p):
    z = T[ii].sum(axis=0,dtype=np.int32)
    z[:w] = Tpole[ii,:w].sum(axis=0,dtype=np.int32)
    r = np.flatnonzero(z%p==0)
    if not len(r):
        return False
    V = np.where((r>=w)|(ii[:,None]>r),T[ii[:,None],r],0)
    t2 = ((D-1+2*ii)**2%p).astype(np.int32)
    return bool(np.any((t2@V)%p==0))

polemask = np.arange(W+1)[:,None]>np.arange(W)[None,:]
p = int(sp.nextprime(2*W+11))
pre = prepare(p)
for D in (0,1,7,p-2):
    T = table(D,p,pre)
    for w in {templates[0][0],W}:
        for H in (0,1,w-1,w,w+2,p-1):
            scale = prod(((j-H)%p or 1) for j in range(w))%p
            y = -H-D
            for i in (0,1,w//2,w):
                v = (-1)**i*prod(y-j for j in range(i))*prod(y+D+j for j in range(i,w))
                assert (v-scale*int(T[i,H])*(H>=w or i>H))%p==0

primes = []
for seed in (330,400,465,540,612,690,772,852,946,1048,1152,1258,
             1366,1480,1596,1720,1810,1910,2020,2140,2260,2380,2500):
    p = int(sp.nextprime(seed))
    pre = prepare(p)
    allowed = np.zeros((len(rows),p),dtype=bool)
    for D in range(p):
        a0 = ((D-1)*((p+1)//2))%p
        collision = (-D)%p
        T = Tpole = None
        for j,(w,h,k,S) in enumerate(templates):
            if collision<=2*w-2:
                # A genuine common modular base point: y=l, H=h' with
                # l+h'=collision and 0<=l<=h'<w kills every B_i.
                allowed[j,a0] = True
                continue
            if T is None:
                T = table(D,p,pre)
                Tpole = T[:,:W]*polemask
            allowed[j,a0] = common(T,Tpole,rows[j],w,D,p)
    for j in range(len(rows)):
        density[j] *= Fraction(int(allowed[j].sum()),p)
        v = alive[j]
        if len(v):
            alive[j] = v[allowed[j,v%p]]
    primes.append(p)
    active = sum(map(len,alive))
    print("prime",p,"remaining (template,a) in [1,2^22]",active,
          "elapsed",round(monotonic()-start,1),flush=True)
    if (active==0 and sum(density)<Fraction(1,10**15)) or monotonic()-start>215:
        break

# Resolve rare finite-interval survivors without weakening the global CRT bound.
def literal_gcd(S,a):
    x = sp.Symbol("x")
    X = sp.Poly(x,x,domain=sp.ZZ)
    w = S[-1]
    d = X**0
    P = d.mul_ground((-1)**w)
    Q = P.mul_ground((2*a+2*w)**2)
    for i in reversed(range(w)):
        d *= X+(a+1+i)
        P *= X-(a+i)
        Q *= X-(a+i)
        if i in S:
            v = d.mul_ground((-1)**i)
            P += v
            Q += v.mul_ground((2*a+2*i)**2)
    return P.gcd(Q)

def cert(m,a,S):
    n = 2*m
    k0 = m-a
    terms = []
    v = Fraction(1)
    for i in range(S[-1]+1):
        k = k0-i
        if i in S:
            terms.extend(((k,(-1)**k*v),(n-k,(-1)**(n-k)*v)))
        if i<S[-1]:
            v *= Fraction(k,n-k+1)
    for j in range(len(terms)):
        z = sum(c*k**j for k,c in terms)
        if z:
            assert j>=4
            return sorted(k for k,_ in terms),j,str(z)
    raise AssertionError("all Vandermonde moments zero")

fixed_mod=fixed_gcd=hits=0
remaining=[]
for j,vs in enumerate(alive):
    w,h,k,S = templates[j]
    for av in vs:
        a = int(av)
        if monotonic()-start>245:
            remaining.append((h,k,a))
            continue
        p = primes[-1]
        for step in range(4):
            p = int(sp.nextprime(p))
            while (-(2*a+1))%p<=2*w-2:
                p = int(sp.nextprime(p))
            D = (2*a+1)%p
            T = table(D,p,prepare(p))
            if not common(T,T[:,:W]*polemask,rows[j],w,D,p):
                fixed_mod+=1
                break
        else:
            G = literal_gcd(S,a)
            fixed_gcd+=1
            for m in G.ground_roots():
                if m.is_Integer and int(m)>=a+w and 2*int(m)>8192:
                    hits+=1
                    m=int(m)
                    print("CERTIFIED weighted hit: checks,offset,m,n,support,deficit,"
                          "first nonzero raw moment/C(n,m-a):",
                          h,k,a,m,2*m,*cert(m,a,S),flush=True)

# By CRT these are exact densities of the surviving periodic sieve sets,
# hence upper bounds for the upper natural densities of actual admissible offsets.
worst = max(range(len(rows)),key=lambda j:density[j])
union = sum(density)
print("primes",primes,"width range",templates[0][0],W)
print("worst single-template CRT fraction",str(density[worst]),"checks",templates[worst][1:3])
print("all-template union upper bound",str(union),
      "ceil(10^18 * bound)",(10**18*union.numerator+union.denominator-1)//union.denominator)
print("fixed cases",len(rows)*N,"extra modular/gcd checks resolving cases",
      fixed_mod,fixed_gcd,"unresolved",len(remaining),"hits",hits)
if remaining:
    print("first unresolved",remaining[:8])
```
