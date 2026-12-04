```python
from itertools import permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from math import factorial

def mul(x,y):
    z=0
    while y:
        if y&1: z^=x
        x=(x<<1)^(11 if x&4 else 0); y>>=1
    return z
def pw(x,n):
    z=1
    for _ in range(n): z=mul(z,x)
    return z
I=tuple(range(8))
def compose(p,q): return tuple(q[i] for i in p)
def typ(p):
    seen=set(); a=[]
    for i in range(len(p)):
        if i not in seen:
            j=i; k=0
            while j not in seen:
                seen.add(j); j=p[j]; k+=1
            a.append(k)
    return tuple(sorted(a,reverse=True))
S=list(permutations(I)); types={p:typ(p) for p in S}
chain=[{I},{tuple(x^b for x in I) for b in I},
       {tuple(mul(a,x)^b for x in I) for a in range(1,8) for b in I},
       {tuple(mul(a,pw(x,e))^b for x in I) for a in range(1,8) for b in I for e in (1,2,4)},
       {tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^v for x in I)
        for a,b,c in permutations(range(1,8),3) if a^b!=c for v in I},
       {p for p,t in types.items() if not len(t)%2},set(S)]
assert all(x<y for x,y in zip(chain,chain[1:]))
sz=list(map(len,chain))
@lru_cache(None)
def parts(n,k=16):
    return ((),) if not n else tuple((i,)+q for i in range(1,min(n,k)+1) for q in parts(n-i,i))
@lru_cache(None)
def chi(lam,cyc):
    if not cyc: return int(not lam)
    r=len(lam); b=[x+r-i-1 for i,x in enumerate(lam)]; s=0
    for x in b:
        y=x-cyc[0]
        if y<0 or y in b: continue
        z=sorted([d for d in b if d!=x]+[y],reverse=True)
        nu=tuple(t for i,d in enumerate(z) if (t:=d-r+i+1)>0)
        s+=(-1)**sum(y<d<x for d in b)*chi(nu,cyc[1:])
    return s
Z=[p for p in parts(16) if not sum(x*(x-1)//2-i*x for i,x in enumerate(p))]
@lru_cache(None)
def join(p,q): return tuple(sorted(p+q,reverse=True))
def dp(a,b):
    v=Counter()
    for p,x in a.items():
        for q,y in b.items(): v[join(p,q)]+=x*y
    return v
profiles=[Counter(types[p] for p in g) for g in chain]
def ker(c):
    return sum(1<<i for i,p in enumerate(Z) if sum(x*chi(p,t) for t,x in c.items()))
def isodd(c): return any((16-len(t))%2 for t in c)
# (u,v,d,s): layer maps p in chain[u], q in chain[v], q*p^{-1} in
# chain[d]; optional layer exchange s. Use only subgroup parameter choices.
def size(G):
    u,v,d,s=G
    return sz[min(u,v)]*sz[min(max(u,v),d)]*(1+s)
def intersect(G,H): return tuple(map(min,zip(G,H)))
D={}
for u,v in product(range(7),repeat=2):
    if u!=v: D[u,v,6,0]=dp(profiles[u],profiles[v])
for u in range(7):
    for d in sorted({0,u,6}|({1} if u<=4 and u>=1 else set())|({5} if u==6 else set())|({2} if u==3 else set())):
        if d==u and d!=6: continue
        N=chain[min(d,u)]
        todo=set(chain[u]); base=Counter(); cross=Counter()
        while todo:
            p=next(iter(todo))
            cos={compose(p,q) for q in N} if d<u else todo.copy()
            todo.difference_update(cos)
            c=Counter(types[q] for q in cos)
            base.update(dp(c,c))
            # For p',q' in this coset, p'q' ranges over p^2 N uniformly.
            cc=c if d>=u else Counter(types[compose(p,q)] for q in cos)
            for t,x in cc.items(): cross[tuple(2*i for i in t)]+=x*len(cos)
        D[u,u,d,0]=base
        D[u,u,d,1]=base+cross
assert all(size(k)==sum(v.values()) for k,v in D.items())
K=(2,2,0,1)
def linter(G):
    u,v,d,s=G
    # Embed the projective nine-set as all of layer 0 and one point of layer 1.
    # The seven fixed inputs preclude a layer exchange.
    return sz[min(u,d,3)]
ks={G:ker(c) for G,c in D.items()}
print("chain orders",sz,"groups",len(D),"distinct zero-content masks",len(set(ks.values())),flush=True)
cases=Counter(); misses=Counter(); examples={}
for G,c in D.items():
    for H,b in D.items():
        if ks[G]&ks[H]: continue
        den=(240 if isodd(c) or isodd(b) else 120)*linter(G)*size(intersect(H,K))
        f=Fraction(size(G)*size(H),size(intersect(G,H))*den)
        cases['uniform']+=1
        if f.denominator>1:
            cases['nonintegral']+=1
            print('UNIFORM OBSTRUCTION',G,H,'count',f,flush=True)
        else:
            two=(f.numerator&-f.numerator).bit_length()-1
            misses[two]+=1; examples.setdefault(two,(G,H,f))
print('same-frame uniform pairs',cases,'2-adic slack',sorted(misses.items()),'tight example',examples.get(0),flush=True)

# Also test right affine overgroups of the translation subgroup, in the same
# coordinates. Small linear groups let us compute actual intersections.
def m16(x,y):
    z=0
    while y:
        if y&1: z^=x
        x=(x<<1)^(19 if x&8 else 0); y>>=1
    return z
def power16(x,e):
    y=1
    for _ in range(e): y=m16(y,x)
    return y
def m4(x,y):
    z=0
    while y:
        if y&1: z^=x
        x=(x<<1)^(7 if x&2 else 0); y>>=1
    return z
def rankchain(p): return next(i for i,C in enumerate(chain) if p in C)
def desc(q):
    flip=q[0]//8
    if any((q[i]//8)^(i//8)!=flip for i in range(16)): return None
    a=tuple(x%8 for x in q[:8]); b=tuple(x%8 for x in q[8:])
    ai=tuple(a.index(i) for i in I)
    return rankchain(a),rankchain(b),rankchain(compose(b,ai)),flip
def afftest(name,lin):
    C=Counter(); bins=Counter()
    for p in lin:
        for v in range(16):
            q=tuple(x^v for x in p)
            C[typ(q)]+=1
            t=desc(q)
            if t is not None: bins[t]+=1
    def ix(G):
        return sum(x for t,x in bins.items() if all(a<=b for a,b in zip(t,G)))
    k=ker(C); n=sum(C.values()); h=ix(K)
    print(name,'order',n,'K intersection',h,'kernel',[Z[i] for i in range(len(Z)) if k>>i&1],flush=True)
    ct=0; tight=[]
    for G,c in D.items():
        if k&ks[G]: continue
        d=(240 if isodd(C) or isodd(c) else 120)*linter(G)*h
        f=Fraction(size(G)*n,ix(G)*d)
        ct+=1
        if f.denominator>1: print('AFFINE OBSTRUCTION',G,name,f,flush=True)
        elif f.numerator%2: tight.append((G,f))
    print('uniform',ct,'odd integral',tight[:3],flush=True)
for exps in [(1,),(1,4),(1,2,4,8)]:
    afftest('Singer'+str(exps),
            {tuple(m16(a,power16(x,e)) for x in range(16)) for a in range(1,16) for e in exps})
for semi in [False,True]:
    for special in [True,False]:
        lin=set()
        for a,b,c,d in product(range(4),repeat=4):
            det=m4(a,d)^m4(b,c)
            if det==0 or special and det!=1: continue
            for e in ([0,1] if semi else [0]):
                F=lambda x:m4(x,x) if e else x
                lin.add(tuple((m4(a,F(x%4))^m4(b,F(x//4)))+
                              4*(m4(c,F(x%4))^m4(d,F(x//4))) for x in range(16)))
        afftest('F4 linear semi,special='+str((semi,special)),lin)
```
