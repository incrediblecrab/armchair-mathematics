```python
# A different way to combine dense and sparse geometries. In A+B over F_q
# keep a spanning matroid N of points in A, and over every point of M in B
# keep its *whole* projective fiber outside A. This includes unions of two
# projective subspaces meeting along a projective subspace. Counts below
# individual flats need not be regular, but counts ABOVE them are regular.
from math import comb, log, exp
from functools import lru_cache
import random,time,numpy as np,sympy as sp

@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def regular(name,r,n):
    Z=[]
    for i in range(r+1):
        if name=="PG": z=[gb(r-i,j-i,n) for j in range(i,r+1)]
        elif name=="AG":
            z=[gb(r-i,j-i,n) if i else (1 if not j else n**(r-j)*gb(r-1,j-1,n)) for j in range(i,r+1)]
        else:z=[comb(n-i,j-i) for j in range(i,r)]+[1]
        Z.append(dict(zip(range(i,r+1),z)))
    return list(range(r+1)),Z

def calc(R,states,up):
    states.sort(key=R)
    idx={s:i for i,s in enumerate(states)}
    return [R(s) for s in states],[{idx[t]:v for t,v in up(s) if v} for s in states]

def ds(M,N):
    A,Z=M; B,Y=N
    return calc(lambda s:A[s[0]]+B[s[1]],[(i,j) for i in range(len(A)) for j in range(len(B))],
        lambda s:(((k,l),v*w) for k,v in Z[s[0]].items() for l,w in Y[s[1]].items()))

def cone(N,M,q):
    A,Z=N; B,Y=M; a=A[-1]
    states=[(s,0) for s in range(len(A))]+[(i,t) for i in range(a+1) for t in range(1,len(B))]
    def rank(s):
        i,t=s
        return i+B[t] if t else A[i]
    def up(s):
        i,t=s
        if not t:
            for k,v in Z[i].items():yield (k,0),v
            i=A[i]
        # Choose the larger intersection with A, the larger projected
        # flat, and a linear lift on a complement of the old projection.
        for u,w in Y[t].items():
            if u:
                for j in range(i,a+1):
                    yield (j,u),w*gb(a-i,j-i,q)*q**((a-j)*(B[u]-B[t]))
    return calc(rank,states,up)

def truncgam(M,cap=22):
    R,Z=M; n=min(R[-1],cap)
    # E^n bounds the number of ordered independent lists of length <=n.
    E=sum(v for t,v in Z[0].items() if R[t]==1)
    bits=E.bit_length()*n+2; base=1<<bits
    Q=[1,1]
    for _ in range(2,n+1):Q.append(Q[-1]-base*Q[-2])
    F=[0]*len(R); F[0]=1; W=[0]*n
    for s,k in enumerate(R):
        if k>=n:break
        W[k]+=F[s]
        for t,v in Z[s].items():
            d=R[t]-k
            if d and R[t]<n:
                F[t]+=(-1 if d%2==0 else 1)*v*Q[d]*F[s]
    for r in range(5,n+1):
        z=sum((-1 if (r-k)%2==0 else 1)*Q[r-k-1]*W[k] for k in range(r))
        g=[]
        for _ in range((r-1)//2+1):
            g.append(z&(base-1)); z>>=bits
        assert z==0 and g[0]>0
        yield r,g

def certify(g):
    d=len(g)-1
    s=exp((log(g[0])-log(g[-1]))/d)
    roots=sorted(z.real*s for z in np.roots([exp(log(c)-log(g[0])+i*log(s)) for i,c in reversed(list(enumerate(g)))]))
    for j in range(d-1):
        v,w=float((roots[j]+roots[j+1])/2).as_integer_ratio()
        z=g[-1]; h=1
        for c in g[-2::-1]:
            h*=w; z=v*z+c*h
        if z*(-1)**(d-j-1)<=0:break
    else:
        if roots[-1]<0:
            return True,min((v-u)/abs(u) for u,v in zip(roots,roots[1:]))
    p=sp.Poly.from_list(g[::-1],sp.Symbol("t"))
    return sum(m for _,m in p.intervals())==d,0

assert list(truncgam(cone(regular("PG",2,3),regular("PG",4,3),3)))==list(truncgam(regular("PG",6,3)))
rng=random.Random(92013)
def sample(r,e):
    kind=rng.choice(["U","U","PG","AG"])
    q=2**e
    n=rng.choice([r,r+1,2*r,q//2,q]) if kind=="U" else 2**rng.choice([i for i in range(1,e+1) if e%i==0])
    if kind=="U": n=max(r,min(n,q+1))
    return regular(kind,r,n),(kind,r,n)

start=time.monotonic(); done=cnt=0; best=(2,None)
while done<5000 and time.monotonic()-start<155:
    e=rng.choice([1,2,4,6,8,12])
    N,p=sample(rng.randint(1,8),e); M,b=sample(rng.randint(1,8),e)
    if rng.random()<.30:
        O,c=sample(rng.randint(1,4),e); M=ds(M,O); b=("sum",b,c)
    K=cone(N,M,2**e); desc=("fiber",p,b,2**e)
    if rng.random()<.35:
        ee=e*rng.choice([1,2]); L,l=sample(rng.randint(1,5),ee)
        if rng.random()<.5:K=cone(K,L,2**ee); desc=("fiber",desc,l,2**ee)
        else:K=cone(L,K,2**ee); desc=("fiber",l,desc,2**ee)
    for r,g in truncgam(K):
        ok,sep=certify(g)
        if not ok:
            print("COUNTEREXAMPLE:",r,desc,g,flush=True)
            raise SystemExit
        if sep<best[0]:best=(sep,(r,desc))
        cnt+=1
    done+=1
print(done,"fiber configurations;",cnt,"truncation polynomials certified;",best)
```
