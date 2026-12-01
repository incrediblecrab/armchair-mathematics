```python
# Compress two disjoint coordinate spaces of a projective geometry
# independently, using generic linear maps over an infinite extension.
# A subspace meeting the summands in dimensions i,j with k mixed
# dimensions has image rank min(a+b, min(i,a)+min(j,b)+k).
import math, random, time
from functools import lru_cache as memo
import numpy as np
import sympy as sp
C=math.comb
@memo(None)
def Q(n,j,q):
    if j<0 or j>n:return 0
    j=min(j,n-j)
    if not j:return 1
    return (q**n-1)*Q(n-1,j-1,q)//(q**j-1)

def comp(A,B,a,b,r,q):
    ty=[(i,j,k) for i in [*range(a),A] for j in [*range(b),B]
        for k in range(min(A-i,B-j,r-1)+1) if min(i,a)+min(j,b)+k<r]
    ty.sort(key=sum);ty.append((A,B,0))
    def row(I,J,K):
        # Count d-subspaces with prescribed exact intersections with
        # the two distinguished disjoint subspaces inside this flat.
        N=I+J+K;out={}
        for idx,(i,j,k) in enumerate(ty):
            if i>I or j>J or i+j+k>N:continue
            cnt=sum((-1)**(t+s)*q**(C(s,2)+C(t,2))*Q(I-i,t,q)*Q(J-j,s,q)*
                    Q(N-i-j-s-t,k-s-t,q)
                    for t in range(min(I-i,k)+1) for s in range(min(J-j,k-t)+1))
            if cnt:out[idx]=Q(I,i,q)*Q(J,j,q)*cnt
        return out
    U=[];H=[]; ranks=[]
    for v,(i,j,k) in enumerate(ty):
        z=row(i,j,k);d=min(r,min(i,a)+min(j,b)+k); ranks.append(d)
        mu={}
        for t,n in z.items():
            if t!=v:
                assert t<v
                for s,c in U[t].items():mu[s]=mu.get(s,0)-n*c
        mu[v]=1;U.append(mu)
        h=[0]*max(1,d);h[0]=abs(mu.get(0,0))
        for s,c in mu.items():
            delta=d-ranks[s]
            assert (-1)**delta*c>=0
            if delta<2 or not c:continue
            for l,w in enumerate(H[s]):
                m=abs(c)*w
                for v0 in range(l+1,l+delta):h[v0]+=m
        H.append(h)
    h=H[-1];assert h==h[::-1]
    g=[]
    for j in range((r-1)//2+1):
        g.append(h[j]-sum(c*C(r-1-2*i,j-i) for i,c in enumerate(g)))
    return h,g

def test(g):
    d=len(g)-1; a=math.log(g[0]); sl=(math.log(g[-1])-a)/d
    u=[math.log(c)-a-j*sl for j,c in enumerate(g)]
    rt=np.roots([math.exp(y-max(u)) for y in u[::-1]])
    if any(v.imag for v in rt):return -1
    u=sorted(math.log(abs(x)) for x in rt)
    return min(y-x for x,y in zip(u,u[1:]))
rng=random.Random(137); start=time.monotonic(); best={}; checked=0
for it in range(5000):
    a=rng.randrange(1,8); b=rng.randrange(1,8)
    if a+b<5:continue
    A=a+rng.choice([0,1,2,5,11]); B=b+rng.choice([0,1,2,4,9])
    r=rng.randrange(5,a+b+1);q=rng.choice([2,4,11,101])
    h,g=comp(A,B,a,b,r,q);s=test(g); checked+=1
    if s<0:
        x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x)
        cert=[(v.degree(),v.count_roots(-sp.oo,0),e) for v,e in p.sqf_list()[1]]
        if any(de!=nr for de,nr,e in cert):
            print("COUNTEREXAMPLE:",(A,B,a,b,r,q),h,g,cert,flush=True);break
    if r not in best or s<best[r][0]:best[r]=(s,(A,B,a,b,r,q))
    if time.monotonic()-start>110:break
print("independent compressions:",checked)
for r in sorted(best):print(r,best[r])
```
