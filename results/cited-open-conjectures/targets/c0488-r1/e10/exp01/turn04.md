```python
from functools import cache
from itertools import product
from math import comb
from collections import Counter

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
    return tuple(x-y for x,y in zip(u,(h+(0,)*(len(u)-len(h)))[::-1]))

def grow(h):
    return min(h,default=0)>=0 and (not h or h[0]==1) and all(y<=M(i,x) for i,(x,y) in enumerate(zip(h,h[1:])))

def L(h):
    return h[1] if len(h)>1 else 0

def Q(h):
    return h[2] if len(h)>2 else 0

@cache
def height(e,n):
    # A component of the quadrics of affine dimension e-a gives
    # e-a algebraically independent linear parameters in its coordinate ring.
    return next(a for a in range(e+1) if comb(e-a+1,2)<=n)

@cache
def fits(h,v,q):
    u=U(v,q)
    if len(h)>len(u) or any(x>y for x,y in zip(h,u)): return False
    for z in (h,tr(lk(h,u))):
        if not grow(z): return False
        if not z: continue
        e=L(z); nq=max(0,q-v+e,height(e,Q(z)))
        if (e,nq)!=(v,q) and not fits(z,e,nq): return False
    return True

def le(x,y): return all(a<=b for a,b in zip(x,y))

@cache
def gs(v,q,s):
    u=U(v,q)
    if s>=len(u): return frozenset()
    if s==0: return frozenset([(1,)])
    if s==1: return frozenset([(1,1)])
    out=set()
    for mid in product(*(range(1,min(u[i],u[s-i])+1) for i in range(1,s//2+1))):
        a=(1,)+mid
        h=a+(a[::-1] if s%2 else a[-2::-1])
        if not fits(h,v,q): continue
        e=L(h); nq=max(0,q-v+e,height(e,Q(h)))
        if (e,nq)!=(v,q):
            if h in gs(e,nq,s): out.add(h)
            continue
        # For a nonzero linear ell, y=G/ann(ell) is Gorenstein of socle
        # degree s-1, and x=G/(ell) is a CI quotient after eliminating ell.
        ys=[]
        for y in gs(v,q,s-1):
            if not le(y,h): continue
            x=tr(tuple(a-b for a,b in zip(h,(0,)+y)))
            if fits(x,v-1,max(0,q-1)): ys.append(y)
        if not ys: continue
        # For each p separately the e-dimensional matrix space ell:G_p->G_{p+1}
        # is injectively parametrized by ell, by the perfect pairing.
        # Apply the projective dimension inequality to its rank loci.
        for p in range(1,(s-1)//2+1):
            a,b=h[p:p+2]
            def codim(r):
                return comb(a-r+1,2) if 2*p+1==s else (a-r)*(b-r)
            r=next(i for i in range(min(a,b)+1) if codim(i)<=e-1)
            if min(y[p] for y in ys)>r: break
        else:
            N=comb(e+1,2)-Q(h)
            if q<2 and N>=2:
                # Either there is a regular quadratic pair, or the N
                # quadrics share ell and their N cofactors annihilate ell.
                if (h not in gs(v,2,s) and min(L(y) for y in ys)>e-N): continue
            out.add(h)
    return frozenset(out)

for q in (1,0):
    s=7-q
    G=gs(5,q,s)
    box=list(product(*(range(d) for d in (2,)*q+(3,)*(5-q))))
    cub=[m for m in box if sum(m)==3]
    for m in cub:
        cnt=Counter(sum(b)-3 for b in box if le(m,b))
        assert tuple(cnt[i] for i in range(s+1)) in G
    print("q; checked principal monomial controls; admissible first rows by embedding dimension:",
          q,len(cub),sorted(Counter(L(z) for z in G).items()))
    print("Pareto-minimal first rows:",
          sorted(z for z in G if not any(w!=z and le(w,z) for w in G)))
    by=Counter(); chk=Counter(); hit=Counter()
    for t,i,j,n in product(range(7,12),range(31),range(46),range(52)):
        o=104-t-i-j-n
        if not 0<=o<=45: continue
        a=(1,5,15,i,j,n,o,t-q,q,0,0)
        if a==(1,5,15,25,29,27,16,6,1,0,0): continue
        b=lk(a,U(5,0))
        if not grow(tr(a)) or not grow(tr(b)): continue
        by[t]+=1
        g=tr(lk(b[:-1],U(5,1)) if q else a)
        if not fits(g,5,q): continue
        chk[t]+=1
        if any(le(w,g) for w in G): hit[t]+=1
    print("t: paired growth, cap precheck, admits first row:",
          [(t,by[t],chk[t],hit[t]) for t in range(7,12)])
```
