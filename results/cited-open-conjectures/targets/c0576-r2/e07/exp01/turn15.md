```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic

E=255
def sub(x,y): return x&y==x
def mask(s): return sum(1<<(i-1) for i in s)
lines={mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def rk(x): return x.bit_count()+min(3,(E^x).bit_count())-int((E^x) in lines)-3
cl=[x|sum(1<<j for j in range(8) if not x>>j&1 and rk(x|1<<j)==rk(x)) for x in range(256)]
F=[x for x in range(256) if cl[x]==x]
R=[r for r in F if rk(r)==3]; H=[K for K in F if rk(K)==4]
star={r:[K for K in H if sub(r,K)] for r in R}
def C(n,k):
    return (-1)**k*comb(k-n-1,k) if n<0 else comb(n,k) if n>=k else 0

# Check the ENTIRE Euler polynomial independently. For F of rank >=3,
# let u_F=alpha-sum_{proper G>=F} x_G, including u_E=alpha.
# These 99 generators are an integral basis on the rank-two-zero slice.
# Both polynomials have total degree <=4. The integral simplex of probes
# sum m_F<=4 is unisolvent (triangular multivariate Newton interpolation).
U=R+H+[E]; n=len(U); idx={x:i for i,x in enumerate(U)}
group=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    f=(0,u,v,u^v,w,u^w,v^w,u^v^w,8)
    group.append([idx[mask(f[i+1] for i in range(8) if x>>i&1)] for x in U])
def blow(a,c,b):
    V=a**4-sum(v**4 for v in b.values())
    Q=C(a-1,4)-sum(C(v,4) for v in b.values())
    for r,s in c.items():
        k=len(star[r]);t=a+(k-1)*s-sum(b.get(K,0) for K in star[r])
        V+=(k-1)*s**4-4*s**3*t
        Q+=(1-t)*C(s,3)+(k-1)*C(s,4)
    return V,Q
def probe(xs):
    b=Counter();c=Counter()
    for x in xs:
        if rk(x)==3:c[x]+=1;b.update(star[x])
        elif rk(x)==4:b[x]+=1
    return blow(len(xs),c,b)[1]
def llpp(xs):
    # L_u^{-1}=1-(1-L_u^{-1}); the Euler characteristic of an indexed
    # subproduct of the latter factors is its dragon-Hall-Rado indicator.
    m=len(xs);ok=[True]*(1<<m);union=[0]*(1<<m);ans=1
    for s in range(1,1<<m):
        bit=s&-s
        union[s]=union[s^bit]|xs[bit.bit_length()-1]
        ok[s]=rk(union[s])>s.bit_count() and all(ok[s^(1<<i)] for i in range(m) if s>>i&1)
        if ok[s]:ans+=(-1)**s.bit_count()
    return ans
tab=[[C(i+j,j+1) for i in range(n)] for j in range(4)]
def addr(s):return sum(col[i] for col,i in zip(tab,s))
beg=monotonic();total=0
for d in range(5):
    N=comb(n+d-1,d);seen=bytearray(N);nr=0
    for s in combinations_with_replacement(range(n),d):
        if seen[addr(s)]:continue
        xs=tuple(U[i] for i in s)
        assert probe(xs)==llpp(xs),(xs,probe(xs),llpp(xs))
        nr+=1
        for g in group:
            seen[addr(sorted(g[i] for i in s))]=1
    assert sum(seen)==N
    total+=N
    print("LLPP degree",d,"probes",N,"symmetry reps",nr,"seconds",round(monotonic()-beg,2),flush=True)
print("Euler polynomial checked at",total,"unisolvent probes; 24 times its quartic part is exactly the V polynomial.",flush=True)

# Sharp witnesses: evaluate the Chow presentation directly, rather than
# using the leading coefficient or the blowup volume in this check.
proper=F[1:-1]
@lru_cache(None)
def deg(fs):
    if any(not sub(x,y) for x,y in zip(fs,fs[1:])):return 0
    if len(set(fs))==4:return 1
    x=next(v for v in fs if fs.count(v)>1)
    A=max((y for y in fs if y<x),default=0); B=min((y for y in fs if y>x),default=E)
    i=(x^A)&-(x^A);j=(B^x)&-(B^x)
    rest=list(fs);rest.remove(x)
    return -sum((int(bool(y&i))-int(bool(y&j)))*deg(tuple(sorted(rest+[y])))
                for y in proper if y!=x and bool(y&i)!=bool(y&j)
                and all(sub(y,v) or sub(v,y) for v in rest))
def chow(z):
    terms=[(x,z[E]*int(bool(x&1))-z[x]) for x in proper]
    terms=[(x,t) for x,t in terms if t]
    def power(fs,v):
        if len(fs)==4:return v*deg(tuple(sorted(fs)))
        return sum(power(fs+(x,),v*t) for x,t in terms if all(sub(x,y) or sub(y,x) for y in fs))
    return power((),1)
def euler_repeated(weights):
    # LLPP by multiplicities, allowing more than four supplied copies.
    rr=sorted(weights,key=rk); ans=0
    def rec(j,m,w):
        nonlocal ans
        if j==len(rr):ans+=w;return
        x=rr[j]
        for t in range(min(weights[x],rk(x)-1-m)+1):
            rec(j+1,m+t,w*(-1)**t*comb(weights[x],t))
    assert all(sub(x,y) for x,y in zip(rr,rr[1:]))
    rec(0,0,1);return ans
r=mask((1,2,3));T=mask((1,2,3,4))
for a,h,c0 in [(8,8,4),(8,7,4),(8,6,6)]:
    weights={r:c0,T:h-c0,E:a-h}
    z={x:sum(v for X,v in weights.items() if sub(X,x)) for x in F}
    intervals=0
    for A,B in combinations(F,2):
        if not sub(A,B):continue
        masses=Counter()
        for X,v in weights.items():
            if sub(X,B) and not sub(X,A):
                p=(X&~A)&-(X&~A);masses[p]+=v
        assert sum(masses.values())==z[B]-z[A]
        assert all(sum(v for p,v in masses.items() if p&G)>=z[G]-z[A]
                   for G in F if sub(A,G) and sub(G,B))
        intervals+=1
    V=chow(z);Q=euler_repeated(weights)
    assert (V,Q)==blow(a,{r:c0},{K:z[K] for K in H})
    print("sharp profile a,h,c",a,h,c0,"integer interval witnesses",intervals,
          "Chow V",V,"LLPP Q",Q,flush=True)
```
