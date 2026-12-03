```python
from functools import cache
from itertools import product, combinations
from collections import Counter
from math import comb
from time import monotonic

@cache
def U(v,q):
    u=(1,)
    for d in (2,)*q+(3,)*(v-q):
        u=tuple(sum(u[max(0,i-d+1):i+1]) for i in range(len(u)+d-1))
    return u

@cache
def M(i,n):
    if not n or not i: return 5 if n else 0
    z=0
    for j in range(i,0,-1):
        if not n: break
        t=j
        while comb(t+1,j)<=n: t+=1
        n-=comb(t,j); z+=comb(t+1,j+1)
    return z-int(i>=2)

def tr(h):
    j=len(h)
    while j and h[j-1]==0: j-=1
    return tuple(h[:j])

def lk(h,u):
    assert len(h)<=len(u)
    return tuple(x-y for x,y in zip(u,(h+(0,)*(len(u)-len(h)))[::-1]))

def grow(h):
    return min(h,default=0)>=0 and (not h or h[0]==1) and all(y<=M(i,x) for i,(x,y) in enumerate(zip(h,h[1:])))

def L(h): return h[1] if len(h)>1 else 0
def Q(h): return h[2] if len(h)>2 else 0
def le(a,b): return len(a)<=len(b) and all(x<=y for x,y in zip(a,b))

@cache
def ht(e,n):
    return next(t for t in range(e+1) if comb(e-t+1,2)<=n)

def eff(h,v,q):
    e=L(h)
    return e,max(0,q-v+e,ht(e,Q(h)))

@cache
def fits(h,v,q):
    u=U(v,q)
    if len(h)>len(u) or any(x>y for x,y in zip(h,u)): return False
    for z in (h,tr(lk(h,u))):
        if not grow(z): return False
        if not z: continue
        ev=eff(z,v,q)
        if ev!=(v,q) and not fits(z,*ev): return False
    return True

@cache
def gs(v,q,s):
    u=U(v,q)
    if s>=len(u): return frozenset()
    if s<=1: return frozenset([(1,)*(s+1)])
    out=set()
    for mid in product(*(range(1,min(u[i],u[s-i])+1) for i in range(1,s//2+1))):
        left=(1,)+mid
        h=left+(left[::-1] if s%2 else left[-2::-1])
        if not fits(h,v,q): continue
        ev=eff(h,v,q)
        if ev!=(v,q):
            if h in gs(*ev,s): out.add(h)
            continue
        # Every nonzero degree-p element gives a principal Gorenstein
        # quotient. Its multiplication matrices form a projective
        # (h[p]-1)-plane, including in positive characteristic.
        for p in range(1,s):
            ambient=(v-1,max(0,q-1)) if p==1 else (v,q)
            ys=[y for y in gs(v,q,s-p) if le(y,h) and fits(
                tr(tuple(a-b for a,b in zip(h,(0,)*p+y))),*ambient)]
            if not ys: break
            for i in range(1,(s-p)//2+1):
                r=min(y[i] for y in ys)-1
                a,b=h[i],h[s-p-i]
                cod=comb(a-r+1,2) if 2*i==s-p else (a-r)*(b-r)
                if cod<h[p]: break
            else:
                N=comb(v+1,2)-Q(h)
                if p==1 and q<2 and N>=2 and h not in gs(v,2,s) and min(L(y) for y in ys)>v-N:
                    break
                continue
            break
        else: out.add(h)
    return frozenset(out)

@cache
def subok(x,f,q):
    return fits(tr(x),5,q) and fits(tr(x),*eff(f,5,q))

def pair_ok(h,f,g,q):
    # f and g denote the principal Hilbert functions for any independent
    # pair in the pencil. Both orders give cyclic colons. Their intersection
    # dualizes to a quotient of EACH principal Gorenstein algebra.
    d1=tuple(x-y for x,y in zip(h,f))
    d2=tuple(x-y for x,y in zip(h,g))
    o=tuple(x+y-z for x,y,z in zip(f,g,h))
    return (min(d1+d2+o)>=0 and subok(d1[::-1],g,q) and subok(d2[::-1],f,q)
            and subok(o,f,q) and subok(o,g,q))

@cache
def exact_pencil(h,q):
    s=len(h)-1
    if not fits(tr(h),5,q): return None
    poss=sorted(f for f in gs(5,q,s) if le(f,h))
    for f in poss:
        if not pair_ok(h,f,f,q): continue
        # Equal first-derivative spans would give a nonscalar centroid
        # operator C on the concise symmetric s-linear tensor F:
        # G(v,...) = F(Cv,...). Polynomials in C again give symmetric
        # tensors killed by the CI (put the operator outside its <=3 slots).
        # A nonzero spectral projection of rank <= e/2, or a highest
        # nonzero nilpotent power, then gives a degree-s inverse form on
        # <= floor(e/2) variables. Cubic CI bounds forbid s>2*floor(e/2).
        if s>3 and s>2*(L(f)//2) and h[s-1]==L(f): continue
        # A full-rank square pencil has a singular member over the
        # algebraic closure, independently in each required degree.
        degs=[i for i in range(1,s//2+1) if h[i]==h[s-i]==f[i]]
        if degs:
            special=[g for g in poss if g!=f and le(g,f) and pair_ok(h,f,g,q)]
            if any(not any(g[i]<f[i] for g in special) for i in degs): continue
        return f,h
    return None

def under(cap,q):
    s=len(cap)-1
    for f in sorted(gs(5,q,s)):
        if not le(f,cap): continue
        mx=[min(x-y,y) for x,y in zip(cap,f)]
        if mx[s]<1: continue
        for mid in product(*(range(n+1) for n in mx[1:s])):
            h=tuple(x+y for x,y in zip(f,(0,)+mid+(1,)))
            w=exact_pencil(h,q)
            if w: return w

start=monotonic()
for q in (1,0):
    s=7-q
    G=gs(5,q,s)
    box=list(product(*(range(d) for d in (2,)*q+(3,)*(5-q))))
    cub=sorted((m for m in box if sum(m)==3),reverse=True)
    mask={e:{m for m in box if le(e,m)} for e in cub}
    for e in cub:
        c=Counter(sum(m)-3 for m in mask[e])
        assert tuple(c[i] for i in range(s+1)) in G
    print("q; principal controls; single rows by embedding dimension:",q,len(cub),
          sorted(Counter(L(z) for z in G).items()),flush=True)
    controls=set()
    for e,f in combinations(cub,2):
        c=Counter(sum(m) for m in mask[e]|mask[f])
        h=tuple(c[s+3-i] for i in range(s+1))
        controls.add(h)
    for h in sorted(controls):
        assert exact_pencil(h,q),("actual monomial terminal row rejected",q,h)
    print("actual pencil terminal rows passed (not merely dominated):",len(controls),
          "of",comb(len(cub),2),"pairs",flush=True)

q=1
u,v=U(5,0),U(5,1)
N=Counter(); covers=[]; examples=[]
for t,i,j,n in product(range(7,12),range(31),range(46),range(52)):
    o=104-t-i-j-n
    if not 0<=o<=45: continue
    a=(1,5,15,i,j,n,o,t-1,1,0,0)
    if a==(1,5,15,25,29,27,16,6,1,0,0): continue
    b=lk(a,u)
    if not grow(tr(a)) or not grow(tr(b)): continue
    g=tr(lk(b[:-1],v))
    if not fits(g,5,1): continue
    N[t,0]+=1
    if any(le(w,g) for w in covers): N[t,1]+=1; continue
    w=under(g,1)
    if w:
        N[t,1]+=1
        covers=[h for h in covers if not le(w[1],h)]+[w[1]]
        examples.append((t,a,g,w))
print("mixed q=1, t/prechecked/surviving the pencil:",[(t,N[t,0],N[t,1]) for t in range(7,12)])
print("terminal cover:",sorted(covers))
print("example passing cap and chain:",examples[:1])
print("elapsed:",round(monotonic()-start,1))
```
