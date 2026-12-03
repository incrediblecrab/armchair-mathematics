```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod, factorial, gcd, lcm
import sympy as sp
from sympy.polys.matrices import DomainMatrix

P = 65537
q = sp.symbols("q")

def inter(a,b):
    return all(x >= z >= y for x,y,z in zip(a,a[1:],b))

def sources(L):
    def rec(t):
        a=t[0]; k=len(a)
        if k==1:
            if a[0]%3==0: yield t
        else:
            for b in product(*(range(y,x+1) for x,y in zip(a,a[1:]))):
                if (sum(a)-sum(b))%3==(0,0,1,2)[k-1]:
                    yield from rec((b,)+t)
    return sorted(rec((L,)))

def exact_block(L):
    top=L+(0,)
    @lru_cache(None)
    def simple(t,k):
        a=t[k]; b=t[k-1] if k else (); up=t[k+1] if k<3 else top
        out=[]
        for i,v in enumerate(a):
            if not v: continue
            c=a[:i]+(v-1,)+a[i+1:]
            if not inter(up,c) or not inter(c,b): continue
            z=v-i
            h=F(prod(z-y+j for j,y in enumerate(b)),
                prod(z-y+j for j,y in enumerate(a) if j!=i))
            if h: out.append((t[:k]+(c,)+t[k+1:],h))
        return out
    @lru_cache(None)
    def step(t,j):
        if j==3: return simple(t,j)
        # E_(5,j) = [E_(5,j+1), E_(j+1,j)] in one-based notation.
        v={}
        for u,x in simple(t,j):
            for a,y in step(u,j+1): v[a]=v.get(a,0)+x*y
        for u,x in step(t,j+1):
            for a,y in simple(u,j): v[a]=v.get(a,0)-x*y
        return [(a,z) for a,z in v.items() if z]
    S=sources(L); cols={}
    for t in S:
        ss=(0,)+tuple(map(sum,t))
        col={}
        for j in range(4):
            w=ss[j+1]-ss[j]
            vec={t:1}
            for d in range(1,w-w%3+1):
                nv={}
                for u,x in vec.items():
                    for a,y in step(u,j): nv[a]=nv.get(a,0)+x*y
                vec={a:z for a,z in nv.items() if z}
                if d%3==0:
                    for a,z in vec.items():
                        assert a not in col
                        col[a]=(z,(w-d)*z)
        cols[t]=col
    O=[]
    for t in S:
        x=t[0][0]; u,v=t[1]
        s=((u+v-x,),)+t[1:]
        if t<s:
            O.append(((t,1),(s,-(-1)**v*(factorial(u-x)//factorial(x-v)))))
        elif t==s and v%2: O.append(((t,1),))
    rows=sorted({a for orb in O for t,_ in orb for a in cols[t]})
    idx={a:i for i,a in enumerate(rows)}
    A=sp.zeros(len(rows),len(O)); B=A.copy()
    for c,orb in enumerate(O):
        for t,h in orb:
            for a,(x,y) in cols[t].items():
                i=idx[a]; A[i,c]+=h*x; B[i,c]+=h*y
    return A,B

def mod(x):
    n,d=sp.fraction(x)
    return int(n)*pow(int(d),-1,P)%P

def minor(A):
    H=[[mod(x) for x in row] for row in A.tolist()]
    perm=list(range(A.rows)); I=[]; J=[]
    for j in range(A.cols):
        k=len(I)
        u=next((i for i in range(k,A.rows) if H[i][j]),None)
        if u is None: continue
        H[k],H[u]=H[u],H[k]; perm[k],perm[u]=perm[u],perm[k]
        inv=pow(H[k][j],-1,P)
        for i in range(k+1,A.rows):
            c=H[i][j]*inv%P
            if c:
                for h in range(j,A.cols): H[i][h]=(H[i][h]-c*H[k][h])%P
        I.append(perm[k]); J.append(j)
    return I,J,A.extract(I,J).det()

for L in [(7,1,1,0),(6,2,1,0),(10,1,1,0)]:
    A,B=exact_block(L)
    I,J,det=minor(A)
    M=A+q*B
    dm=DomainMatrix.from_Matrix(M).to_field()
    K=dm.nullspace(divide_last=True).to_Matrix()
    lifts=[]
    for i in range(K.rows):
        v=[sp.cancel(x) for x in K.row(i)]
        den=sp.lcm_list([sp.denom(x) for x in v])
        v=[sp.Poly(sp.cancel(x*den),q,domain=sp.QQ) for x in v]
        scale=lcm(*(int(y.q) for x in v for y in x.all_coeffs()))
        vv=[sp.expand(x.as_expr()*scale) for x in v]
        g=gcd(*(abs(int(y)) for x in vv for y in sp.Poly(x,q).all_coeffs()))
        v=sp.Matrix([sp.factor(x/g) for x in vv])
        assert all(sp.expand(x)==0 for x in M*v)
        lifts.append(v)
    r0=sp.Matrix.hstack(*lifts).subs(q,0).rank() if lifts else 0
    assert r0==K.rows==A.cols-len(J)
    print("L,sign,shape,R,classical minor I,J,det,mod:",L,-1,A.shape,len(J),I,J,det,mod(det))
    print("formal nullity and independence rank at zero:",K.rows,r0)
    for v in lifts: print("primitive polynomial lift:",list(v))
```
