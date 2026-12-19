```python
from itertools import combinations
from functools import lru_cache
from math import comb
from fractions import Fraction

T = ((0,2),(0,3),(3,6),(3,7),(4,6))
E = tuple(combinations(range(8),2))
bd = tuple(e for e in E if e[1]-e[0] in (1,7))
z = tuple(64**i for i in range(6))
off = 32*sum(z)
def encode(xs): return sum(a*v for a,v in zip(xs,z))
def decode(k): return tuple((k+off)//v%64-32 for v in z)
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
def mul(A,B):
    C={}
    for i,a in A.items():
        for j,b in B.items(): C[i+j]=C.get(i+j,0)+a*b
    return C
def chart(edge):
    p={e:{int(e==edge)*z[5]:1} for e in bd}
    p.update({e:{v:1} for e,v in zip(T,z)})
    def ex(e):
        if e not in p:
            f=next(f for f in reversed(T) if cross(e,f))
            a,b,c,d=sorted((*e,*f))
            C=mul(ex((a,b)),ex((c,d)))
            for k,v in mul(ex((a,d)),ex((b,c))).items(): C[k]=C.get(k,0)+v
            p[e]={k-z[T.index(f)]:v for k,v in C.items()}
        return p[e]
    for e in E: ex(e)
    return p
p=chart((0,7))
for edge in bd:
    actual=chart(edge)
    rhs=[int(tuple(sorted((i,(i+1)%8)))==edge) for i in range(8)]
    eps=sum((-1)**(7-i)*v for i,v in enumerate(rhs))
    rhs[7]-=eps
    u=[0]
    for t in rhs[:-1]: u.append(t-u[-1])
    deg=[u[a]+u[b] for a,b in T]
    for (a,b),A in p.items():
        pred={}
        for k,v in A.items():
            *alpha,r=decode(k)
            rr=eps*r+u[a]+u[b]-sum(i*j for i,j in zip(alpha,deg))
            pred[encode((*alpha,rr))]=v
        assert pred==actual[a,b]
print("edge changes verified: 8 edges x 28 arcs",flush=True)

# Closed boundary profile for arbitrary p05^a p15^d p25^b in this seed.
# J counts p35 choices in the last two factors; k counts u^-1 choices in p05.
def formula(a,d,b):
    C={}
    for J in range(d+b+1):
        Q=a+d+b-J
        for k in range(Q+1):
            c=comb(Q,k)
            for i in range(d+1):
                g=comb(d,i)*comb(b+d-i,J)
                if not g: continue
                for r in range(k+1):
                    h=c*g*comb(k,r)
                    for ell in range(J+k+1):
                        key=encode((J-d,a-J-r+i,-Q+r+ell,-k,-J-k,r))
                        assert key not in C
                        C[key]=h*comb(J+k,ell)
    return C
np=nc=0
def check(a,d,b,A):
    global np,nc
    assert formula(a,d,b)==A,(a,d,b)
    np+=1; nc+=len(A)
A={0:1}
for a in range(9):
    B=A
    for d in range(9-a):
        C=B
        for b in range(9-a-d):
            check(a,d,b,C)
            if a+d+b<8: C=mul(C,p[2,5])
        if a+d<8: B=mul(B,p[1,5])
    if a<8: A=mul(A,p[0,5])
print("all-powers formula vs Ptolemy: products",np,"agreements of nonzero six-exponent coefficients",nc,flush=True)

def extremal(d,q):
    return sum(comb(d,r-1)*comb(d+2,r)*comb(d+2,r-q) for r in range(1,d+2))
for d in (1,2,4,6,12,24,48,96):
    L,C,R=(extremal(d,q) for q in (-1,0,1))
    ratio=Fraction(L*R,C*C)
    print("d",d,"LR/C^2 at 1",ratio if d<=6 else
          f"between {10**6*ratio.numerator//ratio.denominator}/10^6 and {10**6*ratio.numerator//ratio.denominator+1}/10^6",
          "exact tilt endpoint ratio",Fraction(d+1,2*(d+2)),flush=True)
```
