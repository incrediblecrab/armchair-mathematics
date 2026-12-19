```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, factorial, gcd, prod
import numpy as np
import sympy as sp

# Rank 7: certify inequalities for arbitrary gaps. Share the monomial
# index maps between allocations, but keep the integer jets separate.
r = 7
B = comb(r, 2)
ij = list(combinations(range(r), 2))
mons = np.array([0], dtype=np.int64)
maps = []
for i,j in ij:
    inc = [0]+[1 << (4*h) for h in range(i,j)]
    new = np.unique(np.concatenate([mons+v for v in inc]))
    maps.append([np.searchsorted(new,mons+v).astype(np.int32) for v in inc])
    mons = new
print("rank",r,"gap monomials",len(mons),flush=True)

def alloc(n,L):
    if n==1:
        yield (L,)
    else:
        for i in range(L+1):
            for d in alloc(n-1,L-i):
                yield (i,)+d

def order(L):
    ds = sorted(alloc(r,L),key=lambda d:sum(i*k for i,k in enumerate(d)),reverse=True)
    index = {d:i for i,d in enumerate(ds)}
    above = []
    for a,d in enumerate(ds):
        up = set()
        for i,j in ij:
            if d[i]<=d[j]: continue
            v = list(d)
            v[i],v[j] = v[j],v[i]
            b = index[tuple(v)]
            up.update((b,*above[b]))
            v = list(d)
            v[i] -= 1
            v[j] += 1
            b = index[tuple(v)]
            up.update((b,*above[b]))
        above.append(tuple(sorted(up,reverse=True)))
    return ds,above

def jets(d,K):
    fac = factorial(sum(d))//prod(map(factorial,d))
    a = np.array([[fac]+[0]*K],dtype=np.int64)
    majorant = fac
    lim = np.iinfo(np.int64).max
    for (i,j),mp in zip(ij,maps):
        s = d[j]-d[i]
        b = j-i+s
        # Absolute coefficient sum at all gaps=e=1 bounds every integer
        # intermediate (including the partial sums in each coefficient).
        majorant *= abs(b)+j-i+abs(s)
        assert majorant <= lim
        n = max(int(idx[-1]) for idx in mp)+1
        v = np.zeros((n,K+1),dtype=np.int64)
        if b: v[mp[0]] = b*a
        if s: v[mp[0],1:] += s*a[:,:-1]
        for idx in mp[1:]: v[idx] += a
        a = v
    return a

# An integer flow from positive coefficients to negative coefficients above
# them proves that the weighted sum is <=0 on EVERY upper set. Greedy is
# only a sufficient test; unresolved rows get an exact max-flow test.
def unresolved(mat,above):
    v = mat.copy()
    for a,ups in enumerate(above):
        need = np.maximum(0,v[:,a])
        if not need.any(): continue
        for b in ups:
            take = np.minimum(need,np.maximum(0,-v[:,b]))
            v[:,b] += take
            need -= take
            if not need.any(): break
        v[:,a] = need
        # All potential recipients of a are above a, hence already visited.
    return np.flatnonzero(np.any(v>0,axis=1))

def maxclosure(row,above):
    from collections import deque
    n = len(row)
    s,t = n,n+1
    cap = sum(max(0,int(v)) for v in row)
    G = [[] for _ in range(n+2)]
    def arc(a,b,c):
        f = [b,c,None]
        rev = [a,0,f]
        f[2] = rev
        G[a].append(f)
        G[b].append(rev)
    for i,val in enumerate(row):
        v = int(val)
        if v>0: arc(s,i,v)
        if v<0: arc(i,t,-v)
        # Use transitive reduction; avoid quadratic redundant capacities.
        redundant = {c for b in above[i] for c in above[b]}
        for b in above[i]:
            if b not in redundant: arc(i,b,cap+1)
    flow = 0
    while flow<cap:
        lev = [-1]*(n+2)
        lev[s] = 0
        q = deque([s])
        while q:
            a = q.popleft()
            for b,c,_ in G[a]:
                if c and lev[b]<0:
                    lev[b] = lev[a]+1
                    q.append(b)
        if lev[t]<0:
            A = [i for i in range(n) if lev[i]>=0]
            assert sum(int(row[i]) for i in A)==cap-flow
            return A
        ptr = [0]*(n+2)
        def dfs(a,avail):
            if a==t: return avail
            while ptr[a]<len(G[a]):
                edge = G[a][ptr[a]]
                b,c,back = edge
                if c and lev[b]==lev[a]+1:
                    v = dfs(b,min(avail,c))
                    if v:
                        edge[1] -= v
                        back[1] += v
                        return v
                ptr[a] += 1
            return 0
        while flow<cap:
            inc = dfs(s,cap-flow)
            if not inc: break
            flow += inc
    return []

proposed = {
    1:{(1,"S"):F(2),(0,"P"):F(1),(2,"N"):F(1,2),(1,"M"):F(2),
       (0,"M"):F(0),(3,"S"):F(1,2),(2,"P"):F(3,2),(1,"P"):F(2)},
    2:{(1,"S"):F(3),(0,"P"):F(3,2),(2,"N"):F(3),(1,"M"):F(5),(0,"M"):F(1,2)},
    3:{(1,"S"):F(5),(0,"P"):F(9,4)}
}

def certify_caps(L):
    ds,above = order(L)
    K = 4-L
    mats = np.empty((K+1,len(mons),len(ds)),dtype=np.int64)
    for i,d in enumerate(ds):
        a = jets(d,K)
        mats[:,:,i] = a.T
    result = {}
    for (k,typ),trial in proposed[L].items():
        cap = trial
        while True:
            failed = None
            exact_flows = 0
            for start in range(0,len(mons),2048):
                den = mats[0,start:start+2048]
                raw = mats[k,start:start+2048]
                num = (raw if typ=="S" else -raw if typ=="N" else
                       np.maximum(raw,0) if typ=="P" else np.maximum(-raw,0))
                # The sum bound also prevents overflow during transport.
                lim = (int(abs(num).max())*cap.denominator+
                       int(abs(den).max())*cap.numerator)*len(ds)
                assert lim < 2**63
                weights = cap.denominator*num-cap.numerator*den
                for m in unresolved(weights,above):
                    A = maxclosure(weights[m],above)
                    exact_flows += 1
                    if A:
                        v = sum(int(num[m,i]) for i in A)
                        w = sum(int(den[m,i]) for i in A)
                        if w<=0:
                            raise ArithmeticError((L,k,typ,int(mons[start+m]),v,w))
                        failed = F(v,w)
                        break
                if failed is not None: break
            if failed is None: break
            assert failed>cap
            cap = max(failed,(1+cap)*F(5,4))
        result[k,typ] = cap
        print("certified L,k,sign,cap",L,k,typ,str(cap),
              "exact flows on final pass",exact_flows,flush=True)
    return result

caps = {L:certify_caps(L) for L in (1,2,3)}

@cache
def H(n):
    return sum((F(1,i) for i in range(1,n+1)),F(0))

def margins(U,Q):
    def cost(L,k,negative=False):
        S,P = ("N","M") if negative else ("S","P")
        return caps[L][k,S]+sum(caps[L][k-j,P]*(L*U)**j/factorial(j)
                                for j in range(1,k+1))
    e3 = Q(3)+B-cost(3,1)
    e2 = e3*Q(2)+comb(B,2)-2-B*cost(2,1)-cost(2,2,True)
    e1 = (e2*Q(1)+comb(B,3)-B-F(1,2)-(comb(B,2)-1)*cost(1,1)
          -B*cost(1,2,True)-cost(1,3))
    return e3,e2,e1

z = sp.Symbol("z")
U = z+3
for M0 in range(64,1025):
    tail = [sp.Poly(e,z) for e in margins(U,lambda l:M0*U/(2*(l+1)))]
    if all(min(p.all_coeffs())>=0 for p in tail): break
else:
    raise ArithmeticError("no infinite tail certified")
fail = [m for m in range(r,M0) if min(margins(H(m)-1,lambda l:
        max(0,F(m+l,l+1)*(H(m+l)-H(2*l+1)))))<0]
print("rank-7 uniform tail",M0,"polynomials",[p.as_expr() for p in tail],
      "remaining maxima",fail,flush=True)

@cache
def f(n):
    v = [1,0,0,0,0]
    for h in range(1,n+1):
        a = n+1-h
        v = [a*v[k]+(h*v[k-1] if k else 0) for k in range(5)]
    return v

scale = {n:gcd(*(c for i in range(r) for c in f(n-1+i)))
         for n in range(1,max(fail,default=0)+1)}
A = {(n,i):tuple(c//scale[n] for c in f(n-1+i)) for n in scale for i in range(r)}

@cache
def sub(N):
    if not N: return (1,0,0,0,0)
    i = len(N)-1
    a=b=c=d=e=0
    for j,n in enumerate(N):
        v,w,x,y,z = A[n,i]
        h,k,l,m,p = sub(N[:j]+N[j+1:])
        s = 1 if (i+j)%2==0 else -1
        a+=s*v*h
        b+=s*(v*k+w*h)
        c+=s*(v*l+w*k+x*h)
        d+=s*(v*m+w*l+x*k+y*h)
        e+=s*(v*p+w*m+x*l+y*k+z*h)
    return a,b,c,d,e

total = sum(comb(m-1,r-1) for m in fail)
print("finite box size",total,flush=True)
if total<=2500000:
    least = None
    neg=zero=count=0
    for m in fail:
        for prefix in combinations(range(1,m),r-1):
            N = prefix+(m,)
            c = 0
            for j,n in enumerate(N):
                a,b,d,e,h = A[n,r-1]
                v,w,x,y,z0 = sub(N[:j]+N[j+1:])
                t = a*z0+b*y+d*x+e*w+h*v
                c += t if (r-1+j)%2==0 else -t
            if c<=0:
                print("full quartic I",tuple(range(r)),"J",tuple(n-1 for n in N),
                      "D",B+sum(N)-r,"coefficient",c*prod(scale[n] for n in N),flush=True)
            count+=1
            neg+=c<0
            zero+=c==0
            if least is None or c<=least[0]:
                item = (c*prod(scale[n] for n in N),N)
                if least is None or item<least: least=item
    print("rank-7 direct count,negative,zero,minimum(c4,N)",count,neg,zero,least)
else:
    print("finite region not exhausted")
```
