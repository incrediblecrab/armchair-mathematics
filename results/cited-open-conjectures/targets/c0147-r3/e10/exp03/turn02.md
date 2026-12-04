```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from math import prod

# Independent three-variable check, particularly of the reported zero at h=7.
# By Macdonald Cauchy, [P_mu(Y)]s_theta[A Y] = [s_theta(X)]Q_mu(X).
# Thus multiplying by prod_c [arm(c)+1+k*leg(c)] gives the desired C.
# Compute the P-coordinate using the left eigenvector of D_1 in three variables.
delta = (2,1,0)
perms = [(d, (-1)**sum(d[i] < d[j] for i in range(3) for j in range(i+1,3)))
         for d in permutations(delta)]

def corners(t):
    return [tuple(x for x in t[:i]+(t[i]-1,)+t[i+1:] if x)
            for i in range(len(t)) if i+1 == len(t) or t[i] > t[i+1]]

def dimension(t,r):
    a=t+(0,)*(r-len(t))
    return prod(a[i]-a[j]+j-i for j in range(r) for i in range(j))//prod(
        j-i for j in range(r) for i in range(j))

def hooks(mu,k,dual):
    return [((a-j)+1+k*sum(b>=j for b in mu[i+1:]) if dual else
             (a-j)+k*(1+sum(b>=j for b in mu[i+1:])))
            for i,a in enumerate(mu) for j in range(1,a+1)]

def qnums(p,hs,N):
    for h in hs:
        r=[]
        acc=0
        for i in range(min(N+1,len(p)+h-1)):
            if i<len(p): acc+=p[i]
            if i>=h: acc-=p[i-h]
            r.append(acc)
        p=r
    return p

def run(k,mu,lam,parameter,checkdiag=False):
    n=sum(mu)
    H=sum(x-1 for x in hooks(mu,k,False))
    shapes=sorted((n-b-c,b,c) for c in (0,1) for b in range(c,(n-c)//2+1)
                  if n-b-c>=mu[0])
    assert shapes[0]==mu
    spec=lambda eta: Counter(eta[i]+k*delta[i] for i in range(3))
    em=spec(mu)
    diag={}
    for eta in shapes[1:]:
        d=spec(eta)
        d.subtract(em)
        diag[eta]={j:v for j,v in d.items() if v}
    # Include every digit that might be lost when a diagonal pivot starts with q^v.
    D=H+sum(min(p) for p in diag.values())
    left={mu:[1]}
    for eta in shapes[1:]:
        pivot=diag[eta]
        v=min(pivot)
        assert abs(pivot[v])==1
        matrix=defaultdict(Counter)
        for beta in set(permutations(eta)):
            for d,sign in perms:
                g=tuple(beta[i]+d[i]-delta[i] for i in range(3))
                if g not in left and g!=eta: continue
                entry=matrix[g]
                for i in range(3):
                    entry[beta[i]+k*d[i]]+=sign
                for j,u in em.items(): entry[j]-=sign*u
        assert {j:u for j,u in matrix.pop(eta).items() if u}==pivot
        rhs=[0]*(D+1)
        for g,entry in matrix.items():
            f=left[g]
            for j,u in entry.items():
                if u:
                    for i,x in enumerate(f[:D+1-j] if j<=D else []):
                        rhs[i+j]-=u*x
        assert not any(rhs[:v])
        a=rhs[v:]
        D-=v
        tail=[(j-v,u) for j,u in pivot.items() if j>v]
        for i in range(D+1):
            a[i]=(a[i]-sum(u*a[i-j] for j,u in tail if j<=i))*pivot[v]
        left[eta]=a
    assert D==H

    tests=[lam,mu] if checkdiag else [lam]
    bound=6*max(max(dimension(t,2*k),k*sum(dimension(s,2*k) for s in corners(t)))
                for t in tests)
    bits=bound.bit_length()+2
    B=1<<bits
    mask=B-1
    choices=list(combinations(range(2*k),k))
    base_vand=prod((B**j-B**i) for j in range(k) for i in range(j))

    @cache
    def schur(t):
        # Split the 2k-variable bialternant into the two k-row Vandermonde minors.
        e=[v+2*k-1-i for i,v in enumerate(t+(0,)*(2*k-len(t)))]
        minors={}
        for I in choices:
            a=1
            for b,i in enumerate(I):
                for j in I[b+1:]:
                    a=(a<<(bits*e[i]))-(a<<(bits*e[j]))
            a,rem=divmod(a,base_vand)
            assert rem==0
            minors[I]=a
        f=[0]*(sum(t)+k*k+1)
        for I in choices:
            J=tuple(j for j in range(2*k) if j not in I)
            idx=sum(e[j] for j in J)-k*(k-1)//2
            f[idx]+=(-1)**((sum(I)-k*(k-1)//2)%2)*minors[I]*minors[J]
        for i in range(k):
            for j in range(k):
                g=[]
                prev=0
                low=(1<<(bits*i))-1
                for x in f[:-1]:
                    y=x+(prev<<(bits*j))
                    assert y&low==0
                    prev=y>>(bits*i)
                    g.append(prev)
                assert f[-1]==-(prev<<(bits*j))
                f=g
        assert len(f)==sum(t)+1 and min(f)>=0
        return f

    def compute(theta):
        s0=schur(theta)
        sr=[schur(s) for s in corners(theta)]
        s1=[sum(u)*(sum(B**j for j in range(k))) for u in zip(*sr)]
        total=[0]*(H+1)
        for g in shapes:
            val=0
            for d,sign in perms:
                z=g[1]+1-d[1]
                w=g[2]-d[2]
                if w not in (0,1): continue
                s=(s0,s1)[w]
                if 0<=z<len(s): val+=sign*s[z]
            a=[]
            while val:
                u=val&mask
                if u>B//2: u-=B
                assert abs(u)<=bound
                a.append(u)
                val=(val-u)>>bits
            f=left[g]
            for j,u in enumerate(a):
                if u:
                    for i,x in enumerate(f[:H+1-j]):
                        total[i+j]+=u*x
        return qnums(total,hooks(mu,k,True),H)

    ans=compute(lam)
    if checkdiag:
        assert compute(mu)==qnums([1],hooks(mu,k,False),H)
    assert ans==ans[::-1]
    nz=[i for i,x in enumerate(ans) if x]
    neg=[(i,x) for i,x in enumerate(ans) if x<0]
    print((k,parameter),"H",H,"support",(min(nz),max(nz)) if nz else None,
          "edge",ans[nz[0]:nz[0]+3] if nz else [],
          "positive",sum(x>0 for x in ans),"zero",ans.count(0),
          "negative",len(neg),neg[:1],
          "center",ans[H//2] if checkdiag else "-",flush=True)
    schur.cache_clear()
    return (sum(x>0 for x in ans),ans.count(0),len(neg))

tot=[0]*3
for k,v in ([(5,7),(2,2),(5,3),(3,12),(5,5)]+
            [(2,j) for j in range(3,7)]+[(3,j) for j in range(2,12)]):
    if k==2: mu,lam=(6*v,4*v,1),(4*v,3*v,3*v,1)
    if k==3: mu,lam=(3*v+2,3*v,1),(v+2,v+1,v,v,v,v)
    if k==5:
        m=(9*v+3)//2
        mu,lam=(m,m-1,1),(v+1,)*3+(v,)*6
    stats=run(k,mu,lam,v,(k,v) in {(5,7),(2,2),(5,3),(3,12)})
    tot=[a+b for a,b in zip(tot,stats)]
print("overall positive, zero, negative:",tot)
```
