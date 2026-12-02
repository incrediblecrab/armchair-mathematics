```python
from functools import cache
from itertools import product
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

A,X,Y = ring("X,Y", ZZ)

def at_field(q):
    @cache
    def G(n,k):
        if k==0 or k==n:
            return 1
        return G(n-1,k-1)+q**k*G(n-1,k)

    def bracket(k):
        return (q**k-1)//(q-1)

    @cache
    def fact(k):
        return 1 if not k else bracket(k)*fact(k-1)

    @cache
    def weight(V,d,dual):
        h=d-dual
        out=[0]*((sum(V)+h)//2+1)
        for i,v in enumerate(F(V)):
            for j in range(h//2+1):
                out[i+j] += (-1)**(d+1+j)*comb(h-j,j)*v
        return out

    @cache
    def F(T):
        S,I,J=T
        k=sum(T)
        if not k:
            return [1]
        out=[0]*(k//2+1)
        for V in product(range(S+1),range(I+1),range(J+1)):
            s,i,j=V
            d=k-s-i-j
            if d:
                n=G(S,s)*G(I,i)*G(J,j)*q**((S-s)*(i+j))
                for a,w in enumerate(weight(V,d,0)):
                    out[a]+=n*w
        return out

    @cache
    def side(K,N,i,which):
        if N is not None:
            return A.one*(G(N,i)*fact(i))
        var=(X,Y)[which]
        p=A.one
        for l in range(i):
            p*=bracket(K-l)+q**(K-l)*var
        return p

    def tests(r,S,I,J):
        # If N=None, encode every N >= K by var=[N-K]_q.
        # side() is [N choose i]_q [i]_q!, even at i=K+1.
        K=r-2
        g=[A.zero for _ in range((r-1)//2+1)]
        for i in range(1+(K+1 if I is None else I)):
            for j in range(1+min(K+1-i,K+1 if J is None else J)):
                base=side(K,I,i,0)*side(K,J,j,1)
                den=fact(i)*fact(j)
                assert fact(r-1)%den==0
                n0=fact(r-1)//den
                w=[0]*len(g)
                for s in range(min(S,K+1-i-j)+1):
                    n=n0*G(S,s)*q**((S-s)*(i+j))
                    for a,v in enumerate(weight((s,i,j),r-s-i-j,1)):
                        w[a]+=n*v
                for a,v in enumerate(w):
                    if v:
                        g[a]+=base*v
        a,b,c=g[:3]
        return [b*b-4*a*c]+([c*c-4*b*g[3]] if r==7 else [])
    return tests

def degree_bound(r,S):
    # deg F(V) <= binom(rank V,2): each lower multiplicity of
    # rank k in rank h has q-degree <= k*(h-k).
    # At top add bounds for [r-1]!, [S:s], lift, and side numerators.
    K=r-2
    return 2*max(comb(r-1,2)+s*(S-s)+(S-s)*(i+j)+K*(i+j)
                 +comb(s+i+j,2)
                 for s in range(S+1) for i in range(r-s)
                 for j in range(r-s-i))

def certificate(rows):
    # Exact Newton expansion in binom(q-2,k), separately for each X^i Y^j.
    keys=set().union(*(p.keys() for p in rows))
    neg=pos=0
    first=None
    for key in sorted(keys):
        v=[int(p.get(key,0)) for p in rows]
        for k in range(len(rows)):
            if v[0]<0:
                neg+=1
                if first is None:
                    first=(key,k,v[0])
            pos+=v[0]>0
            v=[b-a for a,b in zip(v,v[1:])]
            if not any(v):
                break
    return (pos,neg,int(rows[0].get((0,0),0)),first)

for r,ss in [(6,(2,)),(7,(2,3,4))]:
    cases=[(S,I,None) for S in ss for I in [*range(1,r-2),None]]
    limits={T:degree_bound(r,T[0]) for T in cases}
    rows={T:[[] for _ in range(1+(r==7))] for T in cases}
    for h in range(max(limits.values())+1):
        run=at_field(2+h)
        for T in cases:
            if h<=limits[T]:
                for v,p in zip(rows[T],run(r,*T)):
                    v.append(p)
    for T in cases:
        print("rank/type",r,T,"degree bound",limits[T],
              "(positive count,negative count,base constant,first negative)",
              [certificate(v) for v in rows[T]],flush=True)
```
