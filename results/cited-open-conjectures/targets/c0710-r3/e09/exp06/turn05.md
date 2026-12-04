```python
from math import prod
from sympy import primerange

# The nonbase root on the +600 sheet forces Q1 in 13E1(Q),
# Q2-11*P2 in 13E2(Q). Both marked logarithms generate modulo
# 13: #E(F13) is prime to 13 and v13(log(P))=1 in each case.
curves = [((-200,-75,-24),(0,600)), ((196,441,900),(1764,42336))]
branch = (-15,-10,-7,7,10,15)

def add(U,V,roots,p):
    if U is None: return V
    if V is None: return U
    x,y=U
    z,w=V
    A=-sum(roots)
    if x==z:
        if (w+y)%p==0: return None
        B=sum(roots[i]*roots[j] for i in range(3) for j in range(i))
        m=(3*x*x+2*A*x+B)*pow(2*y,-1,p)%p
    else:
        m=(w-y)*pow(z-x,-1,p)%p
    u=(m*m-A-x-z)%p
    return (u,(m*(x-u)-y)%p)

def mul(n,U,roots,p):
    R=None
    while n:
        if n&1: R=add(R,U,roots,p)
        n//=2
        if n: U=add(U,U,roots,p)
    return R

hits=[]
nearmisses=[]
for p0 in primerange(19,12000):
    p=int(p0)
    sq={x*x%p:x for x in range(p//2+1)}
    def size(z):
        return 1 if not z else (2 if z in sq else 0)
    Ns=[1+sum(size(prod(x-e for e in roots)%p) for x in range(p)) for roots,P in curves]
    if all(N%13 for N in Ns): continue
    filters=[]
    for j,((roots,(x,y)),N,k) in enumerate(zip(curves,Ns,[0,11])):
        if N%13: continue
        d=N//13
        filters.append((j,d,mul(k*d,(x%p,y%p),roots,p)))
    def near(Q):
        return all(mul(d,Q[j],curves[j][0],p)==R for j,d,R in filters)
    def image(S,U,y):
        if U==0: return (None,(0,8820*y%p))
        V=((25-S*S)%p,y)
        if S==0: return (V,None)
        return (V,(44100*pow(S,-2,p)%p,8820*y*pow(S,-3,p)%p))
    inv=[pow(5-e,-1,p) for e in branch]
    before=0
    survivors=[]
    for S,U in [(s,1) for s in range(p)]+[(1,0)]:
        vals=[(S-e*U)*a%p for e,a in zip(branch,inv)]
        if len({v in sq for v in vals if v})>1: continue
        z=prod(e*e*U*U-S*S for e in (7,10,15))%p
        if z not in sq: continue
        h=sq[z]
        for y in {h,(-h)%p}:
            Q=image(S,U,y)
            before+=1
            if near(Q): survivors.append((S,U,y))
    base=image(5,1,600%p)
    assert all(mul(d,base[j],curves[j][0],p)==
               mul(d,tuple(w%p for w in curves[j][1]),curves[j][0],p)
               for j,d,_ in filters)
    if len(nearmisses)<12 or not survivors:
        nearmisses.append((p,Ns,filters,before,len(survivors),survivors[:4]))
    if not survivors:
        hits.append(p)
        if len(hits)>=2:break
print("auxiliary sieve: p, orders, (curve,d,required dQ), seed-compatible points, survivors, examples")
for row in nearmisses: print(row)
print("primes excluding the nonbase root:",hits)

# Audit the dyadic height *difference* on the only surviving seed
# class s=5 mod 32 directly on the original (untwisted) models.
# Compute primitive Kummer duplication pairs mod 2^16. Both the
# first epsilon and the parity after cancelling it must be determined.
from collections import Counter
def dup(a,b,roots,M):
    A=-sum(roots)
    B=sum(roots[i]*roots[j] for i in range(3) for j in range(i))
    C=-prod(roots)
    b2,b4,b6,b8=4*A,2*B,4*C,4*A*C-B*B
    return ((a**4-b4*a*a*b*b-2*b6*a*b**3-b8*b**4)%M,
            (4*a**3*b+b2*a*a*b*b+2*b4*a*b**3+b6*b**4)%M)
def v2(z):return 100 if z==0 else (z&-z).bit_length()-1
M=2**16
for j,(roots,P) in enumerate(curves):
    D=Counter()
    for s in range(5,M,32):
        x=(25-s*s if j==0 else 44100*pow(s,-2,M))%M
        a,b=dup(x,1,roots,M)
        e=min(v2(a),v2(b))
        assert e<16
        c,d=dup(a>>e,b>>e,roots,2)
        D[e,(a>>e)%2,(b>>e)%2,c,d]+=1
    print("dyadic model",j+1,"(epsilon, primitive double parity, quadruple parity):",dict(D))
```
