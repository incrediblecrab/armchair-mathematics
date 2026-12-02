```python
from functools import cache
from itertools import product
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

A,X,Y = ring("X,Y", ZZ)

# None means any private dimension n >= K=r-2. Its variable is [n-K]_q.
# Compute [r-1]_q! times the gamma vector, clearing both Gaussian denominators.
def gamma(r,S,I,J,q,bound=False):
    K = r-2
    @cache
    def G(n,i):
        if i==0 or i==n:
            return 1
        return G(n-1,i-1)+q**i*G(n-1,i)
    @cache
    def bracket(k):
        return (q**k-1)//(q-1)
    fact = [1]
    for k in range(1,r):
        fact.append(fact[-1]*bracket(k))

    @cache
    def F(S,I,J):
        k = S+I+J
        if not k:
            return (1,)
        out = [0]*(k//2+1)
        for s,i,j in product(range(S+1),range(I+1),range(J+1)):
            d=k-s-i-j
            if not d:
                continue
            n=G(S,s)*G(I,i)*G(J,j)*q**((S-s)*(i+j))
            add(out,F(s,i,j),n,d,0)
        return tuple(out)

    def add(out,f,n,d,dual):
        h=d-dual
        for a,v in enumerate(f):
            v=v*n
            for b in range(h//2+1):
                c=comb(h-b,b)
                if not bound and (d+b)%2==0:
                    c=-c
                out[a+b] += v*c

    def side(n,i,var):
        if n is not None:
            return G(n,i)*fact[i]
        p=1
        for l in range(i):
            p *= bracket(K-l)+q**(K-l)*var
        return p

    out=[0 if bound else A.zero for _ in range((r-1)//2+1)]
    for s,i,j in product(range(min(S,r-1)+1),
                         range((r-1 if I is None else min(I,r-1))+1),
                         range((r-1 if J is None else min(J,r-1))+1)):
        d=r-s-i-j
        if d<1:
            continue
        n=G(S,s)*q**((S-s)*(i+j))*(fact[-1]//(fact[i]*fact[j]))
        n=n*side(I,i,1 if bound else X)*side(J,j,1 if bound else Y)
        add(out,F(s,i,j),n,d,1)
    return out

def signs(p,bits):
    # Balanced base-2^bits digits are the exact coefficients in q-2.
    half=1<<(bits-1)
    mask=2*half-1
    pos=neg=0
    for v in p.values():
        v=int(v)
        while v:
            a=((v+half)&mask)-half
            pos+=a>0
            neg+=a<0
            v=(v-a)>>bits
    return pos,neg

def check(r,S,I,J):
    # q=3, X=Y=1 and absolute recurrence weights bound the l1 norm
    # after q=2+z. All multiplicities (including the factorial ratio)
    # have nonnegative coefficients in z,X,Y.
    B=max(gamma(r,S,I,J,3,True))
    bits=(60*B**4).bit_length()+2
    g=gamma(r,S,I,J,2+(1<<bits))
    a,b,c=g[:3]
    polys=[b*b-4*a*c]
    if r==7:
        d=g[3]
        polys.append(c*c-4*b*d)
    sig=[signs(p,bits) for p in polys]
    if all(n==0 and int(p.get((0,0),0))% (1<<bits)>0
           for (_,n),p in zip(sig,polys)):
        return "quadratic inequalities", max(k for k,n in sig)
    if r==6:
        return "inspect",sig
    D=b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    k,n=signs(D,bits)
    if n==0 and int(D.get((0,0),0))%(1<<bits)>0:
        return "cubic discriminant",k
    return "inspect",(sig,(k,n))

for r,ss in [(6,(2,)),(7,(2,3,4))]:
    for S in ss:
        for I in [*range(1,r-2),None]:
            print("rank, shared dim, private dims:",(r,S,I,None),
                  check(r,S,I,None),flush=True)
```
