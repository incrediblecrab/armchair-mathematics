```python
from functools import lru_cache
from itertools import product
from math import isqrt, prod
from sympy import factorint

# 2-isogeny descent over K=Q(sqrt(-2)), whose ring is Euclidean.
# For E: y²=x(x²+A*x+B), the two descent dimensions sum to rank+2.
# All our A are rational or pure imaginary, and B is rational.
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[0],-x[1])
def sub(x,y): return add(x,neg(y))
def mul(x,y): return (x[0]*y[0]-2*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sc(n,x): return (n*x[0],n*x[1])
def norm(x): return x[0]**2+2*x[1]**2
def sq(x): return mul(x,x)
def dv(x,y):
    a,b=mul(x,(y[0],-y[1]))
    m=norm(y)
    assert a%m==b%m==0
    return a//m,b//m
O=(0,0); one=(1,0); D=(0,1)

@lru_cache(None)
def primes(n): return tuple(map(int,factorint(abs(n))))
@lru_cache(None)
def places(p):
    if p==2: return (D,)
    if pow(p-2,(p-1)//2,p)!=1: return ((p,0),)
    for b in range(1,isqrt(p//2)+1):
        a=isqrt(p-2*b*b)
        if a*a+2*b*b==p: return ((a,b),(a,-b))
    raise AssertionError(p)

def tidy(A,B):
    for p in primes(B):
        while B%p**4==0 and A[0]%p**2==A[1]%p**2==0:
            A=(A[0]//p**2,A[1]//p**2)
            B//=p**4
    while B%4==0 and A[0]%2==A[1]%2==0:
        A=(-A[0]//2,-A[1]//2)
        B//=4
    return A,B

# Encode units at the dyadic place by their cosets modulo unit squares
# in O_K/8. Mod 8 suffices since v_D(8)=6>2*v_D(2).
def m8(x): return (x[0]%8,x[1]%8)
u8=[(a,b) for a,b in product(range(8),repeat=2) if a%2]
u2={m8(sq(u)) for u in u8}
uc={u:min(m8(mul(u,z)) for z in u2) for u in u8}
reps=sorted(set(uc.values()))
assert len(reps)==8 and uc[one]==one

@lru_cache(None)
def localclass(x,p,pi):
    assert x!=O
    v=0
    if p==2:
        a,b=x
        while a%2==0: a,b=b,-a//2; v+=1
        return (v%2,uc[m8((a,b))])
    if not pi[1]:
        a,b=x
        while a%p==b%p==0: a//=p; b//=p; v+=1
        return v%2,int(pow((a*a+2*b*b)%p,(p-1)//2,p)!=1)
    t=-pi[0]*pow(pi[1],-1,p)%p
    while (x[0]+t*x[1])%p==0:
        x=dv(x,pi); v+=1
    return v%2,int(pow((x[0]+t*x[1])%p,(p-1)//2,p)!=1)

def cmul(x,y,p):
    return (x[0]^y[0],uc[m8(mul(x[1],y[1]))] if p==2 else x[1]^y[1])

@lru_cache(None)
def residue(p,pi):
    if p==2: return (O,one)
    if pi[1]: return tuple((a,0) for a in range(p))
    return tuple(product(range(p),repeat=2))

def divides(x,p,pi):
    if p==2: return not x[0]%2
    if pi[1]: return not (x[0]*pi[1]-pi[0]*x[1])%p
    return not (x[0]%p or x[1]%p)

def val(x,p,pi):
    if x==O: return 1000000
    n=0
    while divides(x,p,pi):
        x=dv(x,pi); n+=1
    return n

@lru_cache(None)
def admissible(A,B,p,pi):
    rr=residue(p,pi)
    if p==2:
        U=reps
    else:
        ns=next(x for x in rr if x!=O and localclass(x,p,pi)==(0,1))
        U=[one,ns]
    unity=localclass(one,p,pi)
    out=set()
    for parity,u in product(range(2),U):
        d=mul(u,pi) if parity else u
        cl=localclass(d,p,pi)
        if parity and not divides((B,0),p,pi): continue
        if cl==unity or cl==localclass((B,0),p,pi):
            out.add(cl); continue
        # The homogeneous descent quartic, multiplied by d^2:
        # Z²=d³ U⁴+A d² U²V²+B d V⁴. Test both primitive charts.
        middle=mul(A,sq(d))
        ends=mul(d,sq(d)),sc(B,d)
        def chart(a,c,starts):
            stack=[(x,pi,1) for x in starts]
            budget=35000
            while stack:
                x,m,k=stack.pop()
                x2=sq(x)
                f=add(mul(add(mul(a,x2),middle),x2),c)
                if f==O or localclass(f,p,pi)==unity: return True
                # Perturbation by pi^k changes f by a multiple of pi^k.
                # If the unit class is determined, the whole disk fails.
                if k>=val(f,p,pi)+(5 if p==2 else 1): continue
                if k>=13 or budget<len(rr): return True  # retain uncertainty
                budget-=len(rr)
                mm=mul(m,pi)
                stack.extend((add(x,mul(m,z)),mm,k+1) for z in rr)
            return False
        if chart(*ends,rr) or chart(*ends[::-1],(O,)): out.add(cl)
    return frozenset(out)

@lru_cache(None)
def descent(A,B):
    disc=sub(sq(A),(4*B,0))
    assert disc[1]==0 and disc[0]
    gens=[(-1,0)]+[pi for p in primes(B) for pi in places(p)]
    allowed=list(range(1<<len(gens)))
    data=[]
    for p in sorted(set((2,)+primes(B)+primes(disc[0]))):
        for pi in places(p):
            lc=[localclass(g,p,pi) for g in gens]
            ok=admissible(A,B,p,pi)
            classes=[localclass(one,p,pi)]
            for g in lc: classes += [cmul(c,g,p) for c in classes]
            allowed=[j for j in allowed if classes[j] in ok]
            data.append((pi,len(allowed)))
    return len(allowed),data

def bound(A,B):
    A,B=tidy(A,B)
    disc=sub(sq(A),(4*B,0))
    assert disc[1]==0
    A2,B2=tidy(sc(-2,A),disc[0])
    h,hist=descent(A,B)
    k,hist2=descent(A2,B2)
    return (A,B),(h,k),(h*k).bit_length()-3

for case,base,twists,quads in [
    ("013515254",((D,(7,0)),((0,5),one)),[6],[(-1,52),(53,-2)]),
    ("012515354",((D,(7,0)),(one,(0,5))),[3,6],[(53,-2),(54,-3)])
]:
    print("case",case,flush=True)
    for eps in (1,-1):
        (a,b),(c,e)=base
        if eps<0: c,e=(c[0],-c[1]),(e[0],-e[1])
        for twist in twists:
            # Conjugating one line multiplies its K-squareclass by 51.
            htw=twist*(1 if eps==1 else 51)
            for h,k in quads:
                q2=add(sc(h,sq(e)),sc(k,sq(c)))
                q1=sc(-2,add(sc(h,mul(b,e)),sc(k,mul(a,c))))
                q0=add(sc(h,sq(b)),sc(k,sq(a)))
                aE=sc(51*htw,q1)
                bE=sc((51*htw)**2,mul(q2,q0))
                assert bE[1]==0
                model,sizes,ub=bound(aE,bE[0])
                print(" sign,twist,quad",eps,twist,(h,k),"E(A,B)",model,
                      "isogeny class-count bounds",sizes,"rank upper bound",ub,flush=True)
```
