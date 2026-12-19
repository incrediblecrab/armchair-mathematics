```python
from math import prod, isqrt
from random import Random

p = 17
M = p**4

def trim(a):
    while a and not a[-1]: a.pop()
    return a
def sub(a,b):
    return trim([((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%M
                 for i in range(max(len(a),len(b)))])
def mul(a,b):
    if not a or not b: return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return trim([v%M for v in c])
def qr(a,u):
    assert u[-1]==1
    a=a[:]; q=[0]*max(0,len(a)-len(u)+1)
    while len(a)>=len(u):
        j=len(a)-len(u); h=a[-1]; q[j]=h
        for i,k in enumerate(u): a[i+j]=(a[i+j]-h*k)%M
        trim(a)
    return q,a
def ev(a,x):
    r=0
    for v in reversed(a): r=(r*x+v)%M
    return r
def step(D,T):
    u,v=D; x,y=T
    ux=ev(u,x)
    assert ux%p
    k=(y-ev(v,x))*pow(ux,-1,M)%M
    w=sub(v,[(-k*a)%M for a in u])
    b=mul(u,[(-x)%M,1])
    if len(b)<=g+1: return b,w
    b,r=qr(sub(f,mul(w,w)),b)
    assert not r and len(b)==g+1 and b[-1]==1
    return b,qr([(-a)%M for a in w],b)[1]
def nonsingular(u,v):
    def coprime(a,b):
        a,b=trim([i%p for i in a]),trim([i%p for i in b])
        while b:
            while len(a)>=len(b):
                k=len(a)-len(b); h=a[-1]*pow(b[-1],-1,p)%p
                for j,t in enumerate(b): a[k+j]=(a[k+j]-h*t)%p
                trim(a)
            a,b=b,a
        return len(a)==1
    return coprime(u,v) and coprime(u,[j*u[j] for j in range(1,len(u))])
def equalmod(A,B):
    return all(trim([t%p for t in a])==trim([t%p for t in b]) for a,b in zip(A,B))
def coeffs(v):
    return v+[0]*(g-len(v))

def experiment(e,xs):
    global g,f
    g=len(e)//2
    f=[1]
    for z in e: f=mul(f,[(-z)%M,1])
    lifts=[]
    for r in range(p):
        t=ev(f,r)
        if not t%p:
            z,=[z for z in e if z%p==r]
            lifts.append((z%M,0))
        else:
            for a in range(1,p):
                if (a*a-t)%p: continue
                for _ in range(2): a=(a-(a*a-t)*pow(2*a,-1,M))%M
                assert (a*a-t)%M==0
                lifts.append((r,a))
    digits=[]
    for x in xs:
        y=isqrt(prod(x-z for z in e))
        assert y*y==prod(x-z for z in e) and y%p
        P=(x%M,y%M)
        rng=Random(1700+g)
        A=([1],[])
        for _ in range(g):
            A=step(A,rng.choice([T for T in lifts if ev(A[0],T[0])%p]))
        B=A
        def common(A,B):
            T=rng.choice([T for T in lifts if ev(A[0],T[0])%p and ev(B[0],T[0])%p])
            return step(A,T),step(B,T)
        # Keep the difference A-B, not a reduced lift near the identity.
        # A common translation lets every actual addition use a unit denominator.
        for n in range(1,20001):
            for _ in range(500):
                if ev(A[0],P[0])%p: break
                A,B=common(A,B)
            else: raise RuntimeError("could not move support off P")
            A=step(A,P)
            if equalmod(A,B): break
        else: raise RuntimeError("order not found")
        for _ in range(500):
            if nonsingular(*B): break
            A,B=common(A,B)
        else: raise RuntimeError("could not obtain etale support")
        assert equalmod(A,B)
        u,v=B
        du=[(b-a)%M for b,a in zip(u,A[0])]
        if not any(du):
            print("g,x,n",g,x,n,"log divisible by",M,flush=True)
            digits.append(None)
            continue
        d=1
        while all(t%(p*d)==0 for t in du): d*=p
        assert d>=p
        # Solve 2v H = (u_B-u_A)/d in F_p[X]/u.
        cols=[]
        for i in range(g):
            cols.append(coeffs(qr([0]*i+[(2*t)%M for t in v],u)[1]))
        mat=[[col[i]%p for col in cols]+[(du[i]//d)%p] for i in range(g)]
        for i in range(g):
            j=next(j for j in range(i,g) if mat[j][i])
            mat[i],mat[j]=mat[j],mat[i]
            mat[i]=[a*pow(mat[i][i],-1,p)%p for a in mat[i]]
            for j in range(g):
                if j!=i:
                    h=mat[j][i]
                    mat[j]=[(a-h*b)%p for a,b in zip(mat[j],mat[i])]
        H=[row[-1] for row in mat]
        vec=[]
        for i in range(g):
            vec.append(H[-1]%p)
            H=coeffs(qr([0]+H,u)[1])
        vec=tuple(vec)
        print("g",g,"P",(x,y),"order",n,"divisor",d,"log(nD)/divisor mod 17",vec,
              "B",[[t%(p*d) for t in a] for a in B],
              "A",[[t%(p*d) for t in a] for a in A],flush=True)
        digits.append(vec)
    if g==3 and digits[0]:
        h=digits[0]
        print("annihilator reductions with unit value at X=0",
              [tuple((h[j] if i==0 else -h[0] if i==j else 0)%p for i in range(g))
               for j in range(1,g) if h[j]],flush=True)
    if g==2:
        print("log minors",[(a[0]*b[1]-a[1]*b[0])%p for j,a in enumerate(digits)
                            for b in digits[j+1:] if a and b],flush=True)

experiment((-2223375,-1778700,-1617000,711480,847000,1270500,1617000),(0,))
experiment((-10120,-1380,-1265,1012,1320),(0,3795,-4140))
```
