```python
from collections import Counter
from itertools import permutations, accumulate
from math import comb

# Recover the bivariate, UNnormalized F=<J_lambda,Q'_mu> exactly.
# Integrality and inversion of J bound its (q,t)-bidegree by (A,4r):
# J(q^-1,t^-1)=(-1)^(3r) q^-A t^(-4r) J(q,t).
# Delta_t adds at most 2r to the t-degree (at most r transfers in
# each simple-root coordinate). Thus q=t^(6r+1) separates all terms.
rho=(2,1,0)
Weyl=[(w,(-1)**sum(w[i]<w[j] for i,j in ((0,1),(0,2),(1,2))))
      for w in permutations(rho)]

def add(p,f,j,c):
    if not c or not f: return
    if len(p)<j+len(f): p.extend([0]*(j+len(f)-len(p)))
    for i,a in enumerate(f,j): p[i]+=c*a

def trim(p):
    while p and not p[-1]: p.pop()
    return p

def exactdiv(p,den):
    trim(p)
    terms=sorted((i,c) for i,c in den.items() if c)
    d,lc=terms.pop()
    assert abs(lc)==1
    out=[0]*max(0,len(p)-d)
    for j in reversed(range(len(out))):
        c=p[j+d]*lc
        if c:
            out[j]=c
            p[j+d]=0
            for i,b in terms: p[i+j]-=c*b
    assert not any(p)
    return trim(out)

def bivar(r):
    L=6*r+1
    A=comb(2*r,2)+comb(r,2)
    lam=(2*r,r,0)
    el=Counter(L*x+y for x,y in zip(lam,rho))
    hooks=[1]
    for i,width in enumerate(lam):
        for j in range(1,width+1):
            h=L*(width-j)+1+int(i==0 and j<=r)
            old=hooks[:]
            add(hooks,old,h,-1)
    M={lam:hooks}
    F=[]
    for x in range(2*r,r-1,-1):
        for y in range(min(x,3*r-x),(3*r-x+1)//2-1,-1):
            eta=(x,y,3*r-x-y)
            if eta!=lam:
                p=[]
                for w,sign in Weyl[1:]:
                    a=tuple(eta[i]+rho[i]-w[i] for i in range(3))
                    if min(a)<0 or max(a)>2*r: continue
                    src=M[tuple(sorted(a,reverse=True))]
                    diff=Counter(L*b+c for b,c in zip(a,w))
                    diff.subtract(el)
                    for j,c in diff.items(): add(p,src,j,sign*c)
                den=el.copy()
                den.subtract(L*b+c for b,c in zip(eta,rho))
                M[eta]=exactdiv(p,den)
            ker=Counter()
            for a,b,c in set(permutations(eta)):
                for j in range(min(a-r,r-c)+1):
                    h=(a-r-j,j,r-c-j)
                    nz=sum(i>0 for i in h)
                    for i in range(nz+1):
                        ker[sum(h)-nz+i]+=(-1)**(nz-i)*comb(nz,i)
            for j,c in ker.items(): add(F,M[eta],j,c)
    terms=[(*divmod(i,L),c) for i,c in enumerate(F) if c]
    assert max(a for a,b,c in terms)<=A
    return terms

def newton(values):
    out=[]
    while values:
        out.append(values[0])
        values=[b-a for a,b in zip(values,values[1:])]
    return out

def certify(r):
    F=bivar(r)
    n=3*r
    m=n-1
    W=max(b for a,b,c in F)
    A=max(a for a,b,c in F)
    K=W+1
    def normalized(k):
        p=[0]*(A*k+W+1)
        for a,b,c in F: p[a*k+b]+=c
        for _ in range(n): p=list(accumulate(p))
        # Equivalently, all derivatives of F(t^k,t) of orders j<n
        # vanish at 1. Each derivative is a polynomial in k of degree
        # <=j, so checking >=n distinct k proves divisibility for ALL k.
        assert not any(p[-n:])
        return p
    scanned=0
    for k in range(1,K):
        p=normalized(k)
        assert min(p)>=0,(r,k,next((d,c) for d,c in enumerate(p) if c<0))
        scanned+=len(p)
    sample=[normalized(K+h) for h in range(m+1)]
    def val(h,d):
        p=sample[h]
        return p[d] if d<len(p) else 0
    lines=gaps=zlines=zgaps=0
    for a in range(A+1):
        # d=a*k+b, 0<=b<W: the active binomial summands never change.
        for b in range(W):
            coeff=newton([val(h,a*(K+h)+b) for h in range(m+1)])
            if min(coeff)<0:
                return ("inconclusive: signed line difference",r,K,a,b,min(coeff))
            lines+=1
            zlines+=int(not any(coeff))
        # x=d-a*k-W, y=(a+1)*k-1-d, k=K+x+y.
        # Total degree <=m, so mixed Newton differences on x+y<=m
        # exactly recover the polynomial on the entire nonnegative cone.
        yd=[newton([val(x+y,a*(K+x+y)+W+x) for y in range(m+1-x)])
            for x in range(m+1)]
        coeff=[c for j in range(m+1)
               for c in newton([yd[x][j] for x in range(m+1-j)])]
        if min(coeff)<0:
            return ("inconclusive: signed gap difference",r,K,a,min(coeff))
        gaps+=1
        zgaps+=int(not any(coeff))
    return dict(r=r,F_terms=len(F),bidegree=(A,W),K=K,
                finite_entries=scanned,lines=lines,gaps=gaps,
                zero_lines=zlines,zero_gaps=zgaps,all_k_nonnegative=True)

for r in range(2,10):
    print(certify(r),flush=True)
```
