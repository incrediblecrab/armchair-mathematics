```python
# Parallel connections at a common point, optionally followed by deleting
# that point (a 2-sum for two factors). Work with the upper-flat counts
# refined by whether the pole is present and whether it is a coloop locally.
from math import comb,log,exp
from functools import lru_cache
import random,time,numpy as np,sympy as sp

@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def piece(kind,r,q):
    def above(i,j):
        if j<i:return 0
        if kind=="PG":return gb(r-i,j-i,q)
        if kind=="AG":return (1 if j==0 else q**(r-j)*gb(r-1,j-1,q)) if i==0 else gb(r-i,j-i,q)
        return 1 if j==r else comb(q-i,j-i)
    S=[(i,p) for i in range(r+1) for p in (False,True) if (p and i>0) or (not p and i<r)]
    def spans(i):
        if kind=="U":return i==r and q>r
        if kind=="AG":return i>=2 and (q>2 or i>=3)
        return i>=2
    tags=[(i,p,p and spans(i)) for i,p in S]
    rows=[]
    for i,p in S:
        a={}
        for t,(j,b) in enumerate(S):
            if p and not b:continue
            u=above(i,j) if p else (above(i+1,j) if b else above(i,j)-above(i+1,j))
            if u:a[t]=u
        rows.append(a)
    return tags,rows

def glue(M,N):
    A,Z=M; B,Y=N
    pairs=sorted(((i,j) for i in range(len(A)) for j in range(len(B)) if A[i][1]==B[j][1]),key=lambda p:A[p[0]][0]+B[p[1]][0]-A[p[0]][1])
    ix={s:i for i,s in enumerate(pairs)}
    return ([(A[i][0]+B[j][0]-A[i][1],A[i][1],A[i][2] or B[j][2]) for i,j in pairs],
        [{ix[k,l]:v*w for k,v in Z[i].items() for l,w in Y[j].items() if A[k][1]==B[l][1]} for i,j in pairs])

def gam(M,delp,cap=23):
    S,Z=M; n=min(S[-1][0],cap)
    keep=[not delp or not p or b for k,p,b in S]
    E=sum(v for t,v in Z[0].items() if keep[t] and S[t][0]==1)
    bits=E.bit_length()*n+2; base=1<<bits
    Q=[1,1]
    for _ in range(2,n+1):Q.append(Q[-1]-base*Q[-2])
    F=[1]+[0]*(len(S)-1); W=[0]*n
    for s,(k,_,__) in enumerate(S):
        if k>=n:break
        if not keep[s]:continue
        W[k]+=F[s]
        for t,v in Z[s].items():
            d=S[t][0]-k
            if d and keep[t] and S[t][0]<n:
                F[t]+=(1 if d%2 else -1)*v*Q[d]*F[s]
    for r in range(5,n+1):
        z=sum((1 if (r-k)%2 else -1)*Q[r-k-1]*W[k] for k in range(r))
        g=[]
        for _ in range((r-1)//2+1):
            g.append(z&(base-1)); z>>=bits
        assert z==0 and min(g)>0
        yield r,g

def certify(g):
    d=len(g)-1; s=exp((log(g[0])-log(g[-1]))/d)
    roots=sorted(z.real*s for z in np.roots([exp(log(c)-log(g[0])+i*log(s)) for i,c in reversed(list(enumerate(g)))]))
    for j in range(d-1):
        v,w=float((roots[j]+roots[j+1])/2).as_integer_ratio()
        z=g[-1]; h=1
        for c in g[-2::-1]:
            h*=w; z=v*z+c*h
        if z*(-1)**(d-j-1)<=0:break
    else:
        if roots[-1]<0:return True,min((v-u)/abs(u) for u,v in zip(roots,roots[1:]))
    p=sp.Poly.from_list(g[::-1],sp.Symbol("t"))
    return sum(m for _,m in p.intervals())==d,0

# Gluing two triangles then deleting their common edge gives a circuit.
assert dict(gam(glue(piece("U",4,5),piece("U",3,4)),True))[6]==dict(gam(piece("U",6,7),False))[6]
rng=random.Random(926814)
def sample(lo,hi):
    r=rng.randint(lo,hi); k=rng.choice(["U","PG","AG"])
    q=rng.choice([r+1,2*r,10*r,1000]) if k=="U" else rng.choice([2,3,5,31,257])
    return k,r,q
start=time.monotonic(); done=cnt=0; best=(2,None)
while done<3500 and time.monotonic()-start<140:
    a=sample(2,10); b=sample(2,9)
    M=glue(piece(*a),piece(*b)); desc=(a,b)
    if rng.random()<.30:
        c=sample(2,5); M=glue(M,piece(*c)); desc+=(c,)
    for dp in [False,True]:
        for r,g in gam(M,dp):
            ok,sep=certify(g)
            if not ok:
                print("COUNTEREXAMPLE:",r,desc,"delete pole",dp,g,flush=True)
                raise SystemExit
            if sep<best[0]:best=(sep,(r,desc,dp))
            cnt+=1
    done+=1
print(done,"parallel connections;",cnt,"polynomials with/without pole certified;",best)
```
