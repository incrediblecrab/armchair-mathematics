```python
from itertools import combinations, product
from functools import reduce, lru_cache
from operator import xor
from math import gcd, prod, isqrt
from collections import Counter, defaultdict
from fractions import Fraction as F
from sympy import factorint, primerange, Poly, symbols

@lru_cache(None)
def fac(n):
    return tuple((int(p),int(v)) for p,v in factorint(abs(n)).items())
@lru_cache(None)
def sf(n):
    return (-1 if n<0 else 1)*prod(p for p,v in fac(n) if v%2)
def sq(n):
    n=F(n)
    return n>=0 and isqrt(n.numerator)**2==n.numerator and isqrt(n.denominator)**2==n.denominator
def ins(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B:
            B[k]=x
            break
        x^=B[k]
def sc(z,p):
    assert z
    if not p: return int(z<0)
    v=0
    while z%p==0: z//=p; v^=1
    if p==2: return v | (((z-1)//2%2)<<1) | (((z*z-1)//8%2)<<2)
    return v | (int(pow(z%p,(p-1)//2,p)!=1)<<1)
def hil(a,b,p):
    if not p: return a&b
    if p==2: return ((a>>1 & b>>1)^(a & b>>2)^(a>>2 & b))&1
    return ((a&b&((p-1)//2))^(a & b>>1)^(a>>1 & b))&1

def local(E,p):
    B={}
    g=(len(E)-1)//2
    dim=g if not p else 3*g if p==2 else 2*g
    def add(V):
        assert reduce(xor,V)==0
        ins(B,sum(v<<(3*i) for i,v in enumerate(V)))
    for i,e in enumerate(E):
        V=[sc(e-f,p) if j!=i else 0 for j,f in enumerate(E)]
        V[i]=reduce(xor,V)
        add(V)
    if p and len(B)<dim:
        depth=max(dict(fac(e-f)).get(p,0) for e,f in combinations(E,2))
        def candidates():
            yield from range(-10,26)
            for k in range(depth+4):
                t=p**k
                for e in E:
                    for u in range(1,max(9,2*p+1)):
                        if u%p:
                            yield e+t*u
                            yield e-t*u
        seen=set(E)
        for x in candidates():
            if x in seen: continue
            seen.add(x)
            V=[sc(x-e,p) for e in E]
            if not reduce(xor,V):
                add(V)
                if len(B)==dim: break
    assert len(B)<=dim
    return B.values()

def descent(E):
    S=sorted({2}.union(*({p for p,v in fac(e-f)} for e,f in combinations(E,2))))
    G=[-1]+S
    m=len(E)-1
    R={}
    for p in [0]+S:
        A=[sc(g,p) for g in G]
        for b in local(E,p):
            V=[(b>>(3*j))&7 for j in range(m+1)]
            ins(R,sum(hil(a,V[j]^V[-1],p)<<(j*len(G)+i)
                      for j in range(m) for i,a in enumerate(A)))
    ub=m*len(G)-len(R)-m
    assert ub>=0
    return ub,G,R

def classes(G,R,m):
    b=[]
    for i in range(m*len(G)):
        if i not in R:
            x=1<<i
            for k in sorted(R): x|=((R[k]&x).bit_count()%2)<<k
            assert not any((r&x).bit_count()%2 for r in R.values())
            b.append(x)
    els=[0]
    for v in b: els += [v^x for x in els]
    def integer(s): return prod(g for j,g in enumerate(G) if s>>j&1)
    for x in els:
        S=[(x>>(i*len(G)))%2**len(G) for i in range(m)]
        yield tuple(integer(s) for s in S+[reduce(xor,S)])

def quintic(H):
    fs=[dict(fac(h)) for h in H[1:]]
    c=1
    for p in set().union(*fs):
        vs=[f.get(p,0) for f in fs]
        c*=p**(max(vs)+(sum(vs)-max(vs))%2)
    assert c**5%prod(H[1:])==0 and sq(c**5//prod(H[1:]))
    return c,tuple(sorted(-c//h for h in H[1:]))

def sieve(E,D):
    for p in primerange(3,110):
        if len({e%p for e in E})!=5: continue
        ns={j for j in range(1,p) if pow(j,(p-1)//2,p)!=1}
        patterns={0}
        for t in range(p):
            signs=sum(((t-e)%p in ns)<<j for j,e in enumerate(E))
            roots=[j for j,e in enumerate(E) if (t-e)%p==0]
            if roots and signs.bit_count()%2: signs^=1<<roots[0]
            if not signs.bit_count()%2: patterns.add(signs)
        assert all(all(a%p for a in d) for d in D)
        D=[d for d in D if sum((a%p in ns)<<j for j,a in enumerate(d)) in patterns]
    return D

@lru_cache(None)
def erank0(E): return descent(E)[0]==0
def norm(R):
    a,b,c=sorted(R)
    k=prod(p**(2*(v//2)) for p,v in fac(gcd(b-a,c-a)))
    return (0,(b-a)//k,(c-a)//k),a,k
X=symbols('X')
@lru_cache(None)
def tors(E):
    out=set(map(F,E)); level=out.copy()
    for _ in range(2):
        nxt=set()
        for x in level:
            if all(sq(x-e) for e in E):
                A=[F(isqrt((x-e).numerator),isqrt((x-e).denominator)) for e in E]
                for b,c in product((-1,1),repeat=2):
                    u,v,w=A[0],b*A[1],c*A[2]
                    nxt.add(x+u*v+v*w+w*u)
        level=nxt-out
        out.update(nxt)
    a=-sum(E); b=sum(u*v for u,v in combinations(E,2)); c=-prod(E)
    for z in Poly(3*X**4+4*a*X**3+6*b*X**2+12*c*X+4*a*c-b*b,X).ground_roots():
        z=F(int(z.p),int(z.q))
        if sq(prod(z-e for e in E)):
            out.add(z)
            for e in E: out.add(e+F(prod(e-f for f in E if f!=e),z-e))
    assert all(sq(prod(z-e for e in E)) for z in out)
    return tuple(sorted(out))

def solve(H,E,c,D):
    miss=0; used=Counter(); xs=set()
    for d in D:
        opts=[]
        for n in (3,4):
            for I in combinations(range(5),n):
                w=sf(prod(d[i] for i in I)); R=[E[i] for i in I]
                if n==3:
                    A=w; roots=[w*r for r in R]
                else:
                    t=R[0]; A=w*prod(t-r for r in R[1:])
                    roots=[-A//(t-r) for r in R[1:]]
                L,a,k=norm(roots)
                opts.append((max(L),L,a,k,I,A))
        for _,L,a,k,I,A in sorted(opts):
            if not erank0(L): continue
            used[len(I)]+=1
            for v in tors(L):
                u=a+k*v
                if len(I)==3: x=F(u,A)
                elif u: x=E[I[0]]+F(A,u)
                else: continue
                if x and all(x!=e and sq((x-e)/di) for e,di in zip(E,d)): xs.add(x)
            break
        else: miss+=1
    Ts=tuple(sorted(F(c,x) for x in xs))
    assert all(sq(prod(t+h for h in H)) for t in Ts)
    return miss,dict(used),Ts

def canonical(S):
    lo,hi=S[0],S[-1]
    d=gcd(*(h-lo for h in S))
    K=tuple((h-lo)//d for h in S)
    R=tuple((hi-h)//d for h in reversed(S))
    return (K,lo,d) if K<=R else (R,hi,-d)

# Compile the full incidence for compact targets only; rank-filter and then
# choose each next curve by coverage of patterns not yet certified.
lookup={}
for r in combinations(range(1,29),5):
    H=(0,)+r
    lookup[H]=canonical(H)
inc=defaultdict(set)
for n,r in enumerate(combinations(range(1,29),6)):
    P=(0,)+r
    for j in range(7):
        S=P[:j]+P[j+1:]
        K,_,_=lookup[tuple(h-S[0] for h in S)]
        if K[-1]<=9: inc[K].add(n)
eligible={}
for H in inc:
    c,E=quintic(H)
    ub,G,R=descent(E)
    if ub<=1: eligible[H]=(c,E,ub,G,R)
print("Compact eligible curves:",len(eligible),flush=True)

covered=set(); complete={}; partial={}; listed={}
for it in range(min(55,len(eligible))):
    H=min(eligible,key=lambda h:(-len(inc[h]-covered),h))
    c,E,ub,G,R=eligible.pop(H)
    D=sieve(E,list(classes(G,R,4)))
    miss,used,Ts=solve(H,E,c,D)
    listed[H]=Ts
    gain=len(inc[H]-covered)
    if miss: partial[H]=miss
    else:
        complete[H]=Ts
        covered.update(inc[H])
    print("H, marginal coverage, rank bound, surviving classes, solved by degree, missed, nonbranch T:",
          H,gain,ub,len(D),used,miss,tuple(map(str,Ts)),flush=True)
large={h for h,ts in listed.items() if any(t.denominator>10000 for t in ts)}
wins=set(); checked=set(); mx=None
if large:
    for r in combinations(range(1,29),6):
        P=(0,)+r
        for j in range(7):
            S=P[:j]+P[j+1:]
            K,b,d=canonical(S)
            if K not in large: continue
            for t in listed[K]:
                v=d*t-b
                q=v.denominator
                if q<=10000: continue
                for start in range(P[-1]-56,1):
                    a=v.numerator+start*q
                    if (a,q) in checked: continue
                    checked.add((a,q))
                    hits=tuple(i for i in range(57) if sq(a+i*q))
                    mx=len(hits) if mx is None else max(mx,len(hits))
                    if len(hits)>12: wins.add((a,q,hits))
print("Complete, partial, covered patterns, unresolved:",len(complete),len(partial),len(covered),376740-len(covered))
print("Max listed finite denominator:",max([1]+[t.denominator for ts in listed.values() for t in ts]))
print("Large-denominator windows, max hits, winners:",len(checked),mx,sorted(wins))
```
