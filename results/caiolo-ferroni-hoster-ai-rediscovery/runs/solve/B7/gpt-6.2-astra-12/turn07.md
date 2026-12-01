```python
# Elongation is a different operation from truncation: in the d-fold
# elongation, I is independent iff |I|-rank_M(I)<=d. Test elongations of
# geometries and of direct sums, without enumerating their point sets.
from math import comb, log, exp
from functools import lru_cache
import random,time,numpy as np,sympy as sp

@lru_cache(None)
def qb(n,k,q):
    if k==0 or k==n:return 1
    return qb(n-1,k-1,q)+q**k*qb(n-1,k,q)

def prim(kind,r,n):
    if kind=="PG": size=[(n**i-1)//(n-1) for i in range(r+1)]
    elif kind=="AG": size=[0]+[n**(i-1) for i in range(1,r+1)]
    else:size=list(range(r))+[n]
    Z=[]
    for i in range(r+1):
        row={}
        for j in range(i,r+1):
            if kind=="PG":v=qb(r-i,j-i,n)
            elif kind=="AG":v=(1 if j==0 else n**(r-j)*qb(r-1,j-1,n)) if i==0 else qb(r-i,j-i,n)
            else:v=1 if j==r else comb(n-i,j-i)
            row[j]=v
        Z.append(row)
    return list(range(r+1)),size,Z

def ds(M,N):
    R,E,Z=M; S,C,Y=N
    pairs=sorted(((i,j) for i in range(len(R)) for j in range(len(S))),key=lambda p:R[p[0]]+S[p[1]])
    ix={s:i for i,s in enumerate(pairs)}
    return ([R[i]+S[j] for i,j in pairs],[E[i]+C[j] for i,j in pairs],
        [{ix[k,l]:v*w for k,v in Z[i].items() for l,w in Y[j].items()} for i,j in pairs])

def cap(M,r):
    R,E,Z=M
    if r>=R[-1]:return M
    I=[i for i in range(len(R)) if R[i]<r]+[len(R)-1]; ix={s:i for i,s in enumerate(I)}
    return [R[i] for i in I[:-1]]+[r],[E[i] for i in I],[{ix[t]:v for t,v in Z[s].items() if t in ix} for s in I]

def elong(M,d,cut):
    R,E,Z=M; n=min(R[-1]+d,E[-1],cut)
    assert d>0 and E[-1]>=R[-1]+d
    # Invert the table of numbers of upper flats of each type.
    U=[]
    for s,row in enumerate(Z):
        a={}
        for t in sorted(row):
            a[t]=int(t==s)-sum(v*Z[j].get(t,0) for j,v in a.items())
        U.append({t:v for t,v in a.items() if v})
    @lru_cache(None)
    def supers(s,l,m):
        # Supersets of a fixed l-set with closure of type s, by closure
        # type, aggregated over all such superflats.
        out={}
        for j,k in Z[s].items():
            if E[j]<m:continue
            val=k*comb(E[j]-l,m-l)
            for t,mu in U[j].items():
                if R[t]<=m and m<R[t]+d:out[t]=out.get(t,0)+val*mu
        return {t:v for t,v in out.items() if v}
    # (s,l) denotes an unsaturated set of size l spanning old flat type s.
    # (s,-1) denotes a saturated old flat. The top may be a truncation.
    states=[(s,l) for l in range(n) for s in supers(0,0,l)]
    states += [(s,-1) for s in range(len(R)-1) if E[s]-R[s]>=d and R[s]+d<n]
    rank=lambda s: s[1] if s[1]>=0 else R[s[0]]+d
    states.sort(key=rank)
    top=(len(R)-1,-1); states.append(top)
    idx={s:i for i,s in enumerate(states)}
    rows=[]
    for i,(s,l) in enumerate(states):
        row={len(states)-1:1}
        if i<len(states)-1:
            for t,v in Z[s].items():
                if (t,-1) in idx:row[idx[t,-1]]=v
            if l>=0:
                for m in range(l,n):
                    for t,v in supers(s,l,m).items():row[idx[t,m]]=v
        rows.append(row)
    supers.cache_clear()
    return [rank(s) for s in states[:-1]]+[n],[E[s] if l<0 else l for s,l in states],rows

def gam(M):
    R,E,Z=M; n=R[-1]; bits=max(1,E[-1].bit_length())*n+2; base=1<<bits
    Q=[1,1]
    for _ in range(2,n+1):Q.append(Q[-1]-base*Q[-2])
    F=[1]+[0]*(len(R)-1); W=[0]*n
    for s,k in enumerate(R[:-1]):
        W[k]+=F[s]
        for t,v in Z[s].items():
            d=R[t]-k
            if d and R[t]<n:F[t]+=(-1 if d%2==0 else 1)*v*Q[d]*F[s]
    for r in range(5,n+1):
        z=sum((-1 if (r-k)%2==0 else 1)*Q[r-k-1]*W[k] for k in range(r))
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

assert list(gam(elong(prim("U",4,12),3,10)))==list(gam(prim("U",7,12)))
rng=random.Random(137012)
def sample(lo=2,hi=9):
    r=rng.randint(lo,hi); k=rng.choice(["U","PG","AG"])
    n=rng.choice([r+2,2*r,100,10000]) if k=="U" else rng.choice([2,3,7,31,257])
    return k,r,n
start=time.monotonic(); done=cnt=0; best=(2,None)
while done<4000 and time.monotonic()-start<145:
    a=sample(); M=prim(*a); desc=a
    if rng.random()<.36:
        b=sample(1,5); M=ds(M,prim(*b)); desc=("sum",a,b)
    if M[0][-1]>3 and rng.random()<.40:
        r=rng.randint(3,M[0][-1]); M=cap(M,r); desc=("trunc",r,desc)
    slack=M[1][-1]-M[0][-1]
    if slack<1:continue
    d=rng.randint(1,min(9,slack)); K=elong(M,d,19); desc=("elong",d,desc)
    for r,g in gam(K):
        ok,sep=certify(g)
        if not ok:
            print("COUNTEREXAMPLE:",r,desc,g,flush=True)
            raise SystemExit
        if sep<best[0]:best=(sep,(r,desc))
        cnt+=1
    done+=1
print(done,"elongations;",cnt,"truncation polynomials certified;",best)
```
