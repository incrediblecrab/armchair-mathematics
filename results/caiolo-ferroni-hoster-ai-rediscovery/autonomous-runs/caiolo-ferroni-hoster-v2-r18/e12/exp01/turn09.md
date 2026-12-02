```python
from fractions import Fraction as F
from math import comb, gcd
from time import monotonic

def add(a,b,c=1):
    for i,v in enumerate(b): a[i]+=c*v

def T(a,p):
    z=[0]*(len(a)+p)
    v=0
    for i in range(len(z)):
        if i<len(a): v+=a[i]
        if i>p: v-=a[i-p-1]
        z[i]=(-v if p&1 else v)
    return z

def mul(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,d in enumerate(b): z[i+j]+=c*d
    return z

def gamma(a,r):
    a=a[:]; g=[]
    for i in range(r//2+1):
        g.append(a[i])
        for j in range(r-2*i+1): a[i+j]-=g[-1]*comb(r-2*i,j)
    assert not any(a)
    return g

def spike_engine(r):
    # Local prefix J for Boolean graph flats and the exceptional
    # (r-1)-hyperplane on r transversal points.
    JB=[[1]]
    for k in range(1,r):
        a=[0]*(k+1)
        for j in range(k): add(a,T(JB[j],k-j),-comb(k,j))
        JB.append(a)
    JE=[0]*r
    for j in range(r-1): add(JE,T(JB[j],r-1-j),-comb(r,j))

    # Suffix H and B=Z(-1)H for a tip-containing flat on t complete legs.
    HA={}; BA={}
    for t in reversed(range(1,r-1)):
        p=r-t-1
        a=[0]*p+[(-1)**p]
        b=[(-1)**p]+[0]*p
        add(a,T([1],p),-1)
        for j in range(t+1,r-1):
            c=comb(r-t,j-t)
            add(a,T(HA[j],j-t),-c)
            add(b,HA[j],c*(-1)**(j-t))
        HA[t]=a
        add(b,a)
        BA[t]=b

    def compute(E,D):
        # Linear inputs e_0,...,e_{r-1} of the leg sizes, and the number
        # D of dependent full transversals. Computation also works on
        # formal linear combinations of input vectors.
        JA={}
        for t in range(1,r-1):
            a=[0]*(t+2)
            for m in range(t+1):
                add(a,T(JB[m],t+1-m),-E[m]*comb(r-m,t-m))
            for u in range(1,t): add(a,T(JA[u],t-u),-comb(r-u,t-u))
            JA[t]=a
        h1=E[r-1]-r*D
        J=[0]*(r+1)
        for m in range(r-1): add(J,T(JB[m],r-m),-E[m])
        add(J,T(JB[r-1],1),-h1)
        add(J,T(JE,1),-D)
        for t in JA: add(J,T(JA[t],r-t-1),-1)
        A=[[0]*(r+1) for _ in range(r+1)]
        A[r]=J
        for t in JA: add(A[t+1],mul(JA[t],BA[t]))
        HG={}
        for m in reversed(range(r-1)):
            p=r-m
            a=[0]*p+[E[m]*(-1)**p]
            b=[E[m]*(-1)**p]+[0]*p
            add(a,T([1],p),-E[m])
            c=h1*comb(r-1,m)+D*comb(r,m)
            add(a,T([1],p-1),-c)
            b[0]+=(-1)**(p-1)*c
            for j in range(m+1,r-1):
                c=comb(j,m)
                add(a,T(HG[j],j-m),-c)
                add(b,HG[j],(-1)**(j-m)*c)
            for t in range(max(1,m),r-1):
                c=E[m]*comb(r-m,t-m); k=t+1-m
                add(a,T(HA[t],k),-c)
                add(b,HA[t],(-1)**k*c)
            HG[m]=a
            add(b,a)
            add(A[m],mul(JB[m],b))
        out=[gamma(a,r) for a in A]
        assert not any(out[-2])
        return out
    return compute

def sturm(g):
    def prim(a):
        while a and not a[-1]: a.pop()
        if a:
            d=gcd(*a)
            if d>1: a[:]=[v//d for v in a]
        return a
    g=prim(g[:]); h=prim([i*g[i] for i in range(1,len(g))])
    S=[g]
    while h:
        S.append(h)
        u=g[:]
        while len(u)>=len(h):
            k=len(u)-len(h); c=u[-1]*(1 if h[-1]>0 else -1)
            u=[v*abs(h[-1]) for v in u]
            for j,v in enumerate(h): u[k+j]-=c*v
            prim(u)
        g,h=h,[-v for v in u]
    def var(a):
        s=[v>0 for v in a if v]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return len(S[0])-1,len(S[-1])-1,var([v[-1]*(-1)**(len(v)-1) for v in S]),var([v[0] for v in S])

def at(G,Q):
    return [sum(c*Q**i for i,c in enumerate(col)) for col in zip(*G)]

def controls(r,compute):
    # Multiply by r and use the two endpoints of 0 <= D <= e_{r-1}/r.
    # Return the coefficients on e_l(s-2)*(Q-2)^k at both endpoints.
    R=[]; anchors=[]
    for l in range(r):
        e=[comb(r-l,i-l)*2**(i-l) if i>=l else 0 for i in range(r)]
        for D in (0,e[-1]):
            G=compute([r*v for v in e],D)
            for k in range(r+1):
                a=[0]*(r//2+1)
                for i in range(k,r+1): add(a,G[i],comb(i,k)*2**(i-k))
                if l==0 and k in (0,r): anchors.append(a)
                R.append(a)
    return anchors,R

def ev(g,n,shift):
    v=g[-1]
    for j,c in enumerate(reversed(g[:-1]),1): v=v*n+(c << (j*shift))
    return v

def strictcuts(r,A,R):
    assert all(min(g[0],g[-1])>=0 for g in R)
    assert all(min(g[0],g[-1])>0 for g in A)
    d=r//2; C=[]; sign=-1
    for e in range(-2*r-4,r+6):
        for j in range(32,64):
            t=-F(j,32)*F(2)**e
            n=t.numerator; shift=t.denominator.bit_length()-1
            if any(sign*ev(g,n,shift)<=0 for g in A): continue
            if any(sign*ev(g,n,shift)<0 for g in R): continue
            C.append(t); sign=-sign
            if len(C)==d-1: return C
    return C

start=monotonic()
for r in range(4,33):
    compute=spike_engine(r)
    tests=[]
    for q,s,D in [(2,2,2**(r-1)),(3,3,3**(r-1)),(11,11,11**(r-1)),
                  (11,2,sum(comb(r,k) for k in range(r+1) if (k+1)%11==0))]:
        G=compute([comb(r,i)*s**i for i in range(r)],D)
        if r==6 and q==2:
            assert G==[[0,155,3174,1891],[0,768,5544,0],[0,1464,3960,2496],
                       [0,1415,5480,0],[0,760,7160,2960],[0]*4,[155,4017,8411,1415]]
        want=(r//2,0,r//2,0)
        for Q,g in [(None,G[-1]),(q,at(G,q)),(q*q,at(G,q*q))]:
            z=sturm(g)
            if z!=want: print("Sturm exception",r,q,s,D,Q,g,z,flush=True)
            tests.append(z==want)
    A,R=controls(r,compute)
    if min(min(g[0],g[-1]) for g in R)<0 or min(min(g[0],g[-1]) for g in A)<=0:
        print("rank",r,"coefficientwise endpoint sign certificate inconclusive",
              "exact Sturm passes",sum(tests),"/",len(tests),flush=True)
        continue
    C=strictcuts(r,A,R)
    print("base rank",r,"Sturm passes",sum(tests),"/",len(tests),
          "uniform interior cuts",len(C),"of",r//2-1,
          "cuts",list(map(str,C)) if r<=10 or r%5==0 else "(omitted)",
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>210: break
```
