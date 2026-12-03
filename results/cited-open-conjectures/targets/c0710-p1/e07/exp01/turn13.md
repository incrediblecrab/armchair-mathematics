```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
from math import gcd, isqrt
from hashlib import sha256

cut = 1048576
masks = [
    (0,1,2,7,15,23,24,34,38,45,52,53,55),
    (0,1,2,5,15,22,29,34,45,46,51,53,56),
    (0,2,4,11,22,23,24,29,37,45,46,48,56),
    (0,1,2,13,20,23,24,40,41,46,52,53,55),
]

def normal(J):
    t = min(J)
    d = gcd(*(j-t for j in J))
    return t,d,tuple(sorted((j-t)//d for j in J))

def rev(I):
    return tuple(I[-1]-x for x in I[::-1])

def canon(J):
    I = normal(J)[2]
    return min(I,rev(I))

def plus(P,R,A,B):
    if P is None: return R
    if R is None: return P
    x,y=P; z,w=R
    if x==z:
        if y==-w: return None
        m=(3*x*x+2*(A+B)*x+A*B)/(2*y)
    else:
        m=(w-y)/(z-x)
    u=m*m-A-B-x-z
    return u,m*(x-u)-y

def cmp_witness(J,q,a):
    if q <= cut or gcd(q,a)!=1: return False
    V = [a+q*j for j in J]
    return min(V)>0 and all(isqrt(v)**2==v for v in V)

@lru_cache(None)
def witness(d,I):
    _,a,b,c=I
    A=a*(c-b); B=b*(c-a)
    P=(F(a*b),F(a*b*c))
    def extract(W):
        if W is None: return
        r=(W[0]-a*b)/(d*a*b*c)
        q,v=r.numerator,r.denominator
        if cmp_witness([d*j for j in I],q,v):
            return q,v
    def tryR(R,depth):
        D=plus(R,R,A,B)
        if D is None: return
        U=V=P
        for t in range(1,depth+1):
            U=plus(U,D,A,B)
            V=plus(V,(D[0],-D[1]),A,B)
            for W in (U,V):
                w=extract(W)
                if w:return w
    w=tryR(P,7)
    if w:return w
    for h,low,high,depth in [(1,-800,350,6),(1,-4000,4000,8),
                              (2,-7000,1600,8),(3,-14000,2500,8),
                              (4,-24000,3000,8),(5,-24000,4000,8)]:
        H=h*h
        for X in range(max(-B*H,low),high+1):
            if gcd(X,h)>1:continue
            u=X*(X+A*H)*(X+B*H)
            if u<=0 or (Y:=isqrt(u))**2!=u:continue
            w=tryR((F(X,H),F(Y,h**3)),depth)
            if w:return w

# Theorem 1 and Table 2 supply these bounds for unswept steps.
# Check every dilation as well: normalizing at any hit produces a
# squarefree-gcd progression with step divisible by the original q.
limits={7:4,10:4,12:5,15:5,22:6,26:7,35:8,40:9,51:10,52:11}
def density_violations(S):
    out=[]
    for d in range(1,57):
        for t in S:
            U=[(j-t)//d for j in S if j>=t and (j-t)%d==0]
            for N,m in limits.items():
                if sum(x<N for x in U)>m:
                    out.append((t,d,N,m,tuple(x for x in U if x<N)))
    return out

named_seed=(0,1,2,7,12,15)
benchmark=[j for j in range(57) if isqrt(1+24*j)**2==1+24*j]
print("57-term benchmark",len(benchmark),benchmark,flush=True)
for S in masks:
    print("MASK",hex(sum(1<<j for j in S)),S,flush=True)
    U=Counter()
    for J in combinations(S,5):
        t,d,I=normal(J)
        if I[-1]<=18:
            U[canon(J)]+=1
            print("  short copy",J,"t,d,oriented",t,d,I,flush=True)
    print("  classes",sorted(U.items()),"affine interval violations",density_violations(S)[:8],flush=True)
    rows=[];missing=[];best=None
    for J in combinations(S,4):
        t,d,I=normal(J)
        W=witness(d,I)
        if not W:
            missing.append(J);continue
        q,v=W
        initial=v-t*q
        assert cmp_witness(J,q,initial)
        roots=tuple(isqrt(initial+j*q) for j in J)
        rows.append(",".join(map(str,(*J,q,initial,*roots))))
        hits=sum(initial+j*q>=0 and isqrt(initial+j*q)**2==initial+j*q for j in range(57))
        if best is None or hits>best[0]:best=(hits,J,q,initial,roots)
    print("  quartets explicitly witnessed",len(rows),"of",len(list(combinations(S,4))),
          "missing",missing,"largest full-window hit count among witnesses",best,flush=True)
    print("  SHA256 of newline-joined deterministic witness rows",sha256("\n".join(rows).encode()).hexdigest(),flush=True)
    if len(rows)==715 and not density_violations(S):
        print("  first witness row (indices,step,initial,roots)",rows[0],flush=True)
        break
```
