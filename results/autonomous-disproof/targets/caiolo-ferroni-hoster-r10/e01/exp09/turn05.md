```python
from functools import cache
from itertools import product, combinations_with_replacement
from math import comb

# Complete the equal-field dimension ranges not covered in turns 1 and 4.
# None represents every dimension N >= K=r-2 via the variable [N-K]_q.
def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j] += x*y
    return tuple(c)

def field(q,r):
    n,K = r-1,r-2
    B = 2*n+1
    br = [(q**k-1)//(q-1) for k in range(n+1)]
    fac = [1]
    for v in br[1:]:
        fac.append(fac[-1]*v)

    @cache
    def G(N,k):
        if k==0 or k==N:
            return 1
        return G(N-1,k-1)+q**k*G(N-1,k)

    @cache
    def W(V,d,e):
        h = d-e
        out = [0]*((sum(V)+h)//2+1)
        for a,v in enumerate(F(V)):
            for b in range(h//2+1):
                out[a+b] += (-1)**(1+d+b)*comb(h-b,b)*v
        return tuple(out)

    @cache
    def F(T):
        if sum(T)==0:
            return (1,)
        S,I,J = T
        out = [0]*(sum(T)//2+1)
        for V in product(range(S+1),range(I+1),range(J+1)):
            if V==T:
                continue
            s,i,j = V
            m = G(S,s)*G(I,i)*G(J,j)*q**((S-s)*(i+j))
            for a,w in enumerate(W(V,sum(T)-sum(V),0)):
                out[a] += m*w
        return tuple(out)

    @cache
    def side(N,k):
        if N is not None:
            return (fac[k]*G(N,k),)
        if k==0:
            return (1,)
        h = K-k+1
        return mul(side(None,k-1),(br[h],q**h))

    @cache
    def shared(S,i,j):
        # Polynomial coefficients in Z=[S-K]_q if S is variable.
        m = i+j
        out = [[0]*(n+1) for _ in range(n//2+1)]
        for s in range(min(n-m,n if S is None else S)+1):
            den = fac[s]*fac[i]*fac[j]
            assert fac[n]%den==0
            c = (fac[n]//den)*q**(((K if S is None else S)-s)*m)
            p = side(S,s)
            if S is None:
                p = mul(p,tuple(comb(m,h)*(q-1)**h for h in range(m+1)))
            for a,w in enumerate(W((s,i,j),r-s-m,1)):
                for h,v in enumerate(p):
                    out[a][h] += (c*w)*v
        return [[(h*B*B,v) for h,v in enumerate(row) if v] for row in out]

    def test(S,I,J):
        g = [{} for _ in range(n//2+1)]
        for i in range(1+min(n,n if I is None else I)):
            for j in range(1+min(n-i,n if J is None else J)):
                pq = [(k+B*l,x*y) for k,x in enumerate(side(I,i)) if x
                      for l,y in enumerate(side(J,j)) if y]
                for a,row in enumerate(shared(S,i,j)):
                    f = g[a]
                    for h,v in row:
                        for k,w in pq:
                            idx = k+h
                            f[idx] = f.get(idx,0)+w*v
        # The encoded indices add without carrying under a quadratic product.
        def inequality(a,b,c):
            p = {}
            b = list(b.items())
            for l,(i,v) in enumerate(b):
                p[2*i] = p.get(2*i,0)+v*v
                for j,w in b[:l]:
                    p[i+j] = p.get(i+j,0)+2*v*w
            for i,v in a.items():
                t = -4*v
                for j,w in c.items():
                    p[i+j] = p.get(i+j,0)+t*w
            return {k:v for k,v in p.items() if v}
        return [inequality(*g[i:i+3]) for i in range(len(g)-2)]
    return test

def inspect(rows):
    # Every coefficient is a polynomial in q. Forward differences at q=2
    # are its coefficients in the basis binom(q-2,k).
    pos = neg = 0
    for m in set().union(*(row.keys() for row in rows)):
        v = [row.get(m,0) for row in rows]
        while any(v):
            pos += v[0]>0
            neg += v[0]<0
            v = [y-x for x,y in zip(v,v[1:])]
    return pos,neg,rows[0].get(0,0)

for r,missing in [(6,(1,3,None)),(7,(1,None))]:
    n,K = r-1,r-2
    # Each gamma coefficient after scaling by [n]! has q-degree at most:
    # binom(n,2) for the factorial ratio, K*n for the three Gaussian
    # numerators, (K+1)*n for the lift, binom(n,2) for lower F.
    D = 2*(2*comb(n,2)+K*n+(K+1)*n)
    runs = [field(q,r) for q in range(2,3+D)]
    for S in missing:
        cases = [(I,J) for I,J in combinations_with_replacement([*range(1,K),None],2)
                 if sum(K if a is None else a for a in (S,I,J))>=r]
        failures, totalpos, minimum = [],0,None
        for I,J in cases:
            rows = list(zip(*(run(S,I,J) for run in runs)))
            for t,row in enumerate(rows):
                pos,neg,base = inspect(row)
                totalpos += pos
                minimum = base if minimum is None else min(minimum,base)
                if neg or base<=0:
                    failures.append((I,J,t,pos,neg,base))
        print("rank/shared",r,S,"private dimension boxes",len(cases),
              "q degree bound",D,"positive Newton-monomial coefficients",totalpos,
              "minimum base constant",minimum,"failed boxes/inequalities",failures,
              flush=True)
```
