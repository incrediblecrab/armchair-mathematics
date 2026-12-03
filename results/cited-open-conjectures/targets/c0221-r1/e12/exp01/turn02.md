```python
from itertools import combinations, product
from functools import lru_cache
from math import comb
from time import monotonic

P = 65537
rho = (0,0,1,4,9,15)
J = tuple(range(6))
start = monotonic()

@lru_cache(None)
def comp(d,n):
    if d < 0:
        return ()
    if n == 1:
        return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

@lru_cache(None)
def legal(t,h):
    return tuple((S,tuple(a[j]+int(j in S and rho[j]==0) for j in J))
                 for S in combinations(J,h)
                 for a in comp(t-sum(rho[j]==0 for j in S),6))

@lru_cache(None)
def orbit(b):
    S,u = b
    c = (tuple(sorted(1-j if j<2 else j for j in S)),(u[1],u[0])+u[2:])
    orient = -1 if 0 in S and 1 in S else 1
    return min(b,c), b==c, orient, c<b

def project(b,s):
    rep,fixed,orient,flipped = orbit(b)
    if fixed and s != orient:
        return None,0
    return rep,(s*orient if flipped else 1)

def direct(t,s):
    ix = {b:i for i,b in enumerate(b for b in legal(t,3) if project(b,s)==(b,1))}
    echelon = [{} for _ in range(3)]
    for k in range(1,t+1):
        for h in (2,3):
            for b in legal(t-k,h):
                if project(b,s)!=(b,1):
                    continue
                S,u = b
                terms = []
                for j in J:
                    if h==2 and j in S:
                        continue
                    w = u[:j]+(u[j]+k,)+u[j+1:]
                    T = tuple(sorted(S+(j,))) if h==2 else S
                    rep,sign = project((T,w),s)
                    if sign:
                        if h==2 and sum(i<j for i in S)%2:
                            sign = -sign
                        terms.append((ix[rep],sign,rho[j]+17*u[j]))
                for piv,q in zip(echelon,(0,1,7)):
                    v = {}
                    for i,c,a in terms:
                        v[i] = (v.get(i,0)+c*(1+q*a))%P
                    v = {i:x for i,x in v.items() if x}
                    while v:
                        i = min(v)
                        x = v[i]
                        if i not in piv:
                            inv = pow(x,-1,P)
                            piv[i] = {j:y*inv%P for j,y in v.items()}
                            break
                        for j,y in piv[i].items():
                            z = (v.get(j,0)-x*y)%P
                            if z:
                                v[j] = z
                            else:
                                v.pop(j,None)
    return len(ix), tuple(len(B) for B in echelon)

def choose(n,k):
    return comb(n,k) if n>=k else 0

def raw(t):
    dim = trace = 0
    for S in combinations(J,3):
        d = t-sum(j<2 for j in S)
        dim += choose(d+5,5)
        if (0 in S)==(1 in S):
            fixed = sum(choose(d-2*a+3,3) for a in range(d//2+1))
            trace += (-1 if 0 in S else 1)*fixed
    return (dim+trace)//2,(dim-trace)//2

M = [[0,0] for t in range(18)]
for S in combinations(J,3):
    I = set(J)-set(S)
    caps = [int(j>=2)+sum(i<j for i in I) for j in S]
    for b in product(*(range(c) for c in caps)):
        shift = sum(j<2 for j in S)+sum(b)
        for t in range(shift,18):
            d = t-shift
            n = choose(d+2,2)
            tr = -n if 1 in S else d//2+1
            M[t][0] += (n+tr)//2
            M[t][1] += (n-tr)//2

print("t : full legal target (+,-); projected pure ranks (+,-); full legal ranks (+,-); H (+,-)",flush=True)
for t in range(18):
    H = tuple(sum((-1)**len(K)*M[t-sum(K)][s] for a in range(4)
                  for K in combinations((1,2,3),a) if sum(K)<=t) for s in range(2))
    N = raw(t)
    projected = tuple(n-h for n,h in zip(M[t],H))
    full = tuple(n-h for n,h in zip(N,H))
    print(t,N,projected,full,H,flush=True)
    if t<=4:
        ans = tuple(direct(t,s) for s in (1,-1))
        assert ans==tuple((n,(r,r,r)) for n,r in zip(N,full)), (t,ans)
        print("  direct, all raw legal slots at 0,1,7:",ans,flush=True)
print("seconds",round(monotonic()-start,1))
```
