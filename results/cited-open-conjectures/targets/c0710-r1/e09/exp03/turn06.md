```python
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter, defaultdict
from math import gcd, isqrt

@lru_cache(None)
def primes(n):
    n=abs(n); p=2; out=[]
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0: n//=p
        p=3 if p==2 else p+2
    return tuple(out+([n] if n>1 else []))

@lru_cache(None)
def residues(p,m):
    return {i*i%m for i in range(m)}, {i*i%m for i in range(0,m,p)}

def local(d,a,b,p,m):
    S,T=residues(p,m)
    d,a,b=d%m,a%m,b%m
    return (any(((d*z+a)*z+b)%m in S for z in S)
            or any(((b*z+a)*z+d)%m in S for z in T))

@lru_cache(None)
def image(a,b):
    D=[1]
    for p in primes(b): D += [p*s for s in D]
    mods=[(p,{2:256,3:81,5:125}.get(p,p*p))
          for p in sorted({2,*primes(b),*primes(a*a-4*b)})]
    return sum(1 for s in D for d in (s,-s)
               if not(d<0 and b//d<0 and a<=0)
               and all(local(d,a,b//d,p,m) for p,m in mods))

def add(e,P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w: return None
        m=F(sum((x-e[i])*(x-e[i-1]) for i in range(3)),2*y)
    else: m=F(w-y,z-x)
    h=m*m+sum(e)-x-z
    return h,m*(x-h)-y

def sq(n): return n>=0 and isqrt(n)**2==n
def root(x):
    if sq(x.numerator) and sq(x.denominator):
        return F(isqrt(x.numerator),isqrt(x.denominator))

rankzero=set()
def slopes(H):
    u,v,w=H
    if (u+v+w)%2: return
    e=(-v*w,-u*w,-u*v); b=u*v*w
    m=(u+v+w)//2; x=m*m+sum(e); y=-m*x-b
    if x and y:
        n=sum((x-e[i])*(x-e[i-1]) for i in range(3))
        d=4*y*y; n=n*n+d*(sum(e)-2*x)
        if all(n!=d*z for z in (*e,x)): return
    for j in range(3):
        h=e[j]-e[j-1]; k=e[j]-e[j-2]; a=h+k; B=h*k
        n=image(a,B)
        if n>4: continue
        t=image(-2*a,a*a-4*B)
        assert n*t>=4
        if n*t<8: break
    else: return
    rankzero.add(H)
    P=(0,b); C={None}; V=P
    while V not in C:
        C.add(V)
        assert len(C)<=8
        V=add(e,V,P)
    G2={None,*((s,0) for s in e)}
    G={add(e,V,W) for V in C for W in G2}
    if len(G)==8:
        extra=set()
        for V in G-G2:
            x,y=V; rs=[root(x-s) for s in e]
            if None in rs: continue
            for signs in product((-1,1),repeat=3):
                a,c,d=[s*r for s,r in zip(signs,rs)]
                if a*c*d!=-y: continue
                h=a*c+c*d+d*a
                W=(x+h,-y-(a+c+d)*h)
                assert add(e,W,W)==V
                extra.update(add(e,W,D) for D in G)
                break
        G.update(extra)
    bound=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        if any((e[i]-e[i-1])%p==0 for i in range(3)): continue
        S=residues(p,p)[0]; n=1
        for z in range(p):
            k=(z-e[0])*(z-e[1])*(z-e[2])%p
            n+=1 if k==0 else 2 if k in S else 0
        bound=gcd(bound,n)
        if bound==len(G): break
    if bound!=len(G): return
    return sorted({F(V[0],b) for V in G if V and V[0]>0
                   and all(root(1+h*F(V[0],b)) is not None for h in H)})

bad=set(); checks=[]
for H in combinations(range(1,70),3):
    if gcd(*H)!=1: continue
    ts=slopes(H)
    if ts is None: continue
    for g in range(1,69//H[-1]+1):
        R=tuple(g*h for h in H)
        for t in ts:
            n,b=(t/g).as_integer_ratio()
            q=n*b; a=b*b
            hits={j for j in range(R[-1]-69,70) if sq(a+j*q)}
            count,k=max((sum(j in hits for j in range(k,k+70)),k)
                        for k in range(R[-1]-69,1))
            checks.append((R,str(t/g),count))
            if count>=14:
                print("WIN",70,q,a+k*q,sorted(j-k for j in hits if k<=j<k+70))
                raise SystemExit
        bad.add(R)
print("independent isogeny rank-zero shapes, winning-window forbidden raw quartets, positive checks:",
      len(rankzero),len(bad),checks,flush=True)

def raw(K): return tuple(j-K[0] for j in K[1:])
def bits(K): return sum(1<<j for j in K)
unit_bad=[]
for K in combinations(range(14),4):
    R=raw(K); g=gcd(*R)
    if (tuple(5*j for j in R) in bad or
        (len({k%5 for k in K})==4 and tuple(j//g for j in R) in rankzero)):
        unit_bad.append(bits(K))
lane=[m for m in range(1<<14) if not any(m&k==k for k in unit_bad)]
print("single unit lane: quartet-admissible counts by size",sorted(Counter(m.bit_count() for m in lane).items()),flush=True)
bench=[i for i in range(70) if sq(1+24*i)]
print("benchmark",len(bench),bench,flush=True)

def case_blocks(c,r):
    D=list(range(c,70,25))
    L=[list(range((c+s*r)%5,70,5)) for s in (-1,1)]
    I=sorted(D+L[0]+L[1])
    ix={z:(s,1<<j) for s,V in enumerate([*L,D]) for j,z in enumerate(V)}
    blocks=[]
    for K in combinations(I,4):
        if raw(K) not in bad: continue
        masks=[0,0,0]
        for k in K:
            s,i=ix[k]; masks[s]|=i
        a,b,d=masks
        if d or (a and b): blocks.append((a,b,d))
    return len(D),blocks

blocks={(c,r):case_blocks(c,r) for c in range(25) for r in (1,2)}
def exact_count(lane,cases):
    # The jth bit indexes a possible second-lane subset. For fixed choices
    # in the first lane and the divisible lane, clear exactly those bits
    # that would complete a forbidden quartet. Count supports, not SAT models.
    mx=max(m.bit_count() for m in lane)
    L=[m for m in lane if m.bit_count()>=14-3-mx]
    sizes=defaultdict(int); singles=[0]*14
    for j,m in enumerate(L):
        v=1<<j; sizes[m.bit_count()]|=v
        for k in range(14):
            if (m>>k)&1: singles[k]|=v
    @lru_cache(None)
    def contains(m):
        if not m: return (1<<len(L))-1
        i=m&-m
        return singles[i.bit_length()-1]&contains(m-i)
    sub={}
    for m in L:
        ks=[j for j in range(14) if m&(1<<j)]
        sub[m]=[bits(k) for n in range(4) for k in combinations(ks,n)]
    ans={}
    for case in cases:
        nd,bs=blocks[case]
        count=0
        for D in range(1<<nd):
            n=D.bit_count()
            if n+2*mx<14: continue
            no=defaultdict(int)
            for a,b,d in bs:
                if d&D==d: no[a]|=contains(b)
            for A in L:
                possible=sizes[14-n-A.bit_count()]
                if not possible: continue
                for a in sub[A]:
                    possible &= ~no[a]
                    if not possible: break
                count+=possible.bit_count()
        ans[case]=count
    return ans

ans=exact_count(lane,blocks)
print("14-supports after quartets alone: total, nonzero cases",sum(ans.values()),
      [(k,v) for k,v in ans.items() if v],flush=True)
if any(ans.values()):
    L=[m for m in lane if m.bit_count()<=6 and
       all(((m>>i)&4095).bit_count()<=5 for i in range(3))]
    res=exact_count(L,[k for k,v in ans.items() if v])
    print("with unit-lane Q(12), Q(14): total, nonzero cases",sum(res.values()),
          [(k,v) for k,v in res.items() if v],flush=True)
```
