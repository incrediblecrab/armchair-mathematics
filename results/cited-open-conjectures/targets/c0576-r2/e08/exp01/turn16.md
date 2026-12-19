```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from collections import Counter
from functools import lru_cache
from math import factorial, prod, comb
from time import monotonic

E=255
def sub(x,y): return x&y==x
def mask(xs): return sum(1<<(i-1) for i in xs)
def label(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
fano={mask((i,j,i^j)) for i,j in cb(range(1,8),2)}
rk=[s.bit_count()-3+(2 if (E^s) in fano else min(3,(E^s).bit_count())) for s in range(256)]
cl=[s|sum(1<<j for j in range(8) if not s>>j&1 and rk[s|1<<j]==rk[s]) for s in range(256)]
F=[s for s in range(256) if cl[s]==s]
L,R,H=([s for s in F if rk[s]==k] for k in (2,3,4))
U=L+R+H
proper=[s for s in F if s not in (0,E)]
grp=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    p=[(u if i&1 else 0)^(v if i&2 else 0)^(w if i&4 else 0) for i in range(1,8)]+[8]
    grp.append([mask(p[j] for j in range(8) if s>>j&1) for s in range(256)])
rh={r:[h for h in H if sub(r,h)] for r in R}
lr={l:[r for r in R if sub(l,r)] for l in L}
lh={l:[h for h in H if sub(l,h)] for l in L}
def C(x,k): return prod(range(x-k+1,x+1))//factorial(k)

@lru_cache(None)
def ring_degree(alpha,fs):
    assert alpha+len(fs)==4
    distinct=sorted(set(fs),key=rk.__getitem__)
    if any(not sub(x,y) for x,y in zip(distinct,distinct[1:])): return 0
    if alpha:
        top=distinct[-1] if distinct else 0
        j=(E^top)&-(E^top)
        return sum(ring_degree(alpha-1,tuple(sorted((*fs,g)))) for g in proper
                   if sub(top,g) and g&j)
    if len(distinct)==4: return 1
    f=next(s for s in distinct if fs.count(s)>1)
    ix=distinct.index(f)
    A=distinct[ix-1] if ix else 0
    B=distinct[ix+1] if ix+1<len(distinct) else E
    i=(f^A)&-(f^A); j=(B^f)&-(B^f)
    rem=list(fs); rem.remove(f)
    return -sum(ring_degree(0,tuple(sorted((*rem,g)))) for g in proper
                if g!=f and g&i and not g&j and all(sub(g,s) or sub(s,g) for s in distinct))
def chow(z,supp):
    v=0
    for k in range(5):
        for fs in cwr(supp,k):
            coeff=24//(factorial(4-k)*prod(factorial(n) for n in Counter(fs).values()))
            v+=coeff*8**(4-k)*prod(-z[s] for s in fs)*ring_degree(4-k,tuple(sorted(fs)))
    return v

def ordinary(z):
    V=4096-sum(z[h]**4 for h in H); Q=35-sum(C(z[h],4) for h in H)
    for r in R:
        c=z[r]; x=8-sum(z[h] for h in rh[r]); y=len(rh[r])-1
        V-=4*x*c**3+3*y*c**4
        Q+=(1-x-y*c)*C(c,3)+y*C(c,4)
    for l in L:
        d=z[l]
        if not d: continue
        x=8-sum(z[r] for r in lr[l]); y=len(lr[l])-1
        uv=[(z[h]-sum(z[r] for r in lr[l] if sub(r,h)),sum(sub(r,h) for r in lr[l])-1) for h in lh[l]]
        def vol(u,v): return 6*u*u*d*d+8*u*v*d**3+3*v*v*d**4
        V-=vol(x,y)-sum(vol(u,v) for u,v in uv)
        Q-=sum((t-1)*(C(x+y*t-1,2)-sum(C(u+v*t,2) for u,v in uv)) for t in range(2,d+1))
    return V,Q

@lru_cache(None)
def legal_terms(supp):
    terms=[]
    for k in range(1,5):
        for fs in cwr(supp,k):
            allowed=True
            for n in range(1,k+1):
                for part in cb(fs,n):
                    flat=0
                    for g in part: flat|=g
                    if rk[flat]<=n:
                        allowed=False; break
                if not allowed: break
            if allowed: terms.append((k,tuple(Counter(fs).items())))
    return terms
def llpp(z):
    y={}
    for s in U+[E]:
        n=z[s]-sum(w for g,w in y.items() if sub(g,s))
        if n: y[s]=n
    q=1; v=0
    for k,terms in legal_terms(tuple(y)):
        q+=(-1)**k*prod(C(y[s],n) for s,n in terms)
        if k==4:
            v+=(24//prod(factorial(n) for s,n in terms))*prod(y[s]**n for s,n in terms)
    return v,q

# In the Newton interpolation basis, incomparable mixed forward differences
# of chi vanish: they contain ([O(E_F)]-1)([O(E_G)]-1)=0 for disjoint
# boundary divisors. This matroid is realizable over an infinite field of
# characteristic two. In Chow the identical support restriction is (1.1).
# The expanded ordinary polynomials' flag support was checked in turn 15.
start=monotonic(); labelled=Counter(); probes=Counter(); flags=Counter()
for length in range(4):
    left={fs for fs in cb(U,length) if all(sub(x,y) for x,y in zip(fs,fs[1:]))}
    while left:
        fs=min(left); orb={tuple(g[x] for x in fs) for g in grp}
        assert orb<=left
        left-=orb; flags[length]+=1
        for ns in product(range(1,5),repeat=length):
            if sum(ns)>4: continue
            z=dict.fromkeys(F,0); z[E]=8; z.update(zip(fs,ns))
            calc=ordinary(z); actual=llpp(z)
            assert calc==actual and calc[0]==chow(z,fs),(tuple(map(label,fs)),ns,calc,actual)
            labelled[length]+=len(orb); probes[length]+=1
    print("support length",length,"flag orbits",flags[length],"weighted probes",probes[length],
          "labelled probes",labelled[length],flush=True)
print("exact identities: full V=Chow ring=LLPP leading term; full Q=LLPP signed Euler;",
      sum(probes.values()),"probes representing",sum(labelled.values()),
      "determining lattice points; seconds",round(monotonic()-start,1))
```
