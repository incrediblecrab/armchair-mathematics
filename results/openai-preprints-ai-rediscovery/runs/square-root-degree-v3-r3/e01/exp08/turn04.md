```python
from math import comb
from itertools import product
from functools import lru_cache
from collections import Counter

# Resolve the maximum separately for each actual profile degree: using 8 as
# the cutoff could miss a useful lower-degree gate with cutoff 4*sqrt(deg Q).
W = [[comb(12-j,k-j) if k >= j else 0 for j in range(5)] for k in range(13)]
profiles = []
for a,u,v,w,z in product(range(2),range(13),range(67),range(13),range(2)):
    b,c = u-12*a,v-11*u+66*a
    R,T = z-a-b-c,12*z-w-b-2*c
    Q = (a,b,c,4*R-T,T-3*R)
    if all(0 <= sum(x*y for x,y in zip(Q,W[k])) <= comb(12,k) for k in range(3,11)):
        profiles.append(Q)
deg = lambda Q: max((j for j in range(1,5) if Q[j]),default=0)
print("profile counts by degree:",sorted(Counter(map(deg,profiles)).items()),flush=True)

# Complementing both inputs and outputs replaces Q by 1-Q(1-p) and t by
# 17-t. It reflects fixed points and preserves signed slope.
def reflect(Q):
    return tuple(int(k==0)-(-1)**k*sum(comb(j,k)*Q[j] for j in range(k,5)) for k in range(5))
assert set(map(reflect,profiles)) == set(profiles)

K = 64
S = 2**K
SS = S*S
tol = SS//10**9
def horner(co,l,r):
    a = b = co[-1]*S
    for v in co[-2::-1]:
        a,b = v*S+a*(l if a>=0 else r)//S, v*S-((-b*(r if b>=0 else l))//S)
    return a,b

best = [0]*5
records = [[] for _ in best]
for t in range(1,9):
    m = t-1
    dc = 16*comb(15,m)
    peak = -((-S*dc*m**m*(15-m)**(15-m))//15**15)
    @lru_cache(None)
    def point(n,k):
        if k and n%2==0:
            return point(n//2,k-1)
        d = 2**k
        N = sum(comb(16,i)*n**i*(d-n)**(16-i) for i in range(t,17))
        D = d**16
        E = dc*n**m*(d-n)**(15-m)*S
        return (N*S//D,-((-N*S)//D),E//d**15,-((-E)//d**15),
                tuple(d*N**j*D**(4-j) for j in range(5))+(n*D**4,))
    @lru_cache(None)
    def cell(n,k):
        a,b = point(n,k),point(n+1,k)
        return (n*(S>>k),(n+1)*(S>>k),a[0],b[1],min(a[2],b[2]),
                peak if 15*n<=m*2**k<=15*(n+1) else max(a[3],b[3]),a[4],b[4])
    for Q in profiles:
        h = deg(Q)
        if h==0:
            continue
        deriv = tuple(i*Q[i] for i in range(1,h+1))
        todo = [(0,0)]
        while todo:
            n,k = todo.pop()
            q,r,p,s,bl,bh,A,B = cell(n,k)
            yl,yh = horner(Q[:h+1],p,s)
            if yl>r or yh<q:
                continue
            dl,dh = horner(deriv,p,s)
            dl,dh = dl*(bl if dl>=0 else bh),dh*(bh if dh>=0 else bl)
            low,high = max(0,dl,-dh),max(-dl,dh)
            if high<best[h]:
                continue
            if dh<SS or dl>SS:
                lv = sum(Q[i]*A[i] for i in range(5))-A[5]
                rv = sum(Q[i]*B[i] for i in range(5))-B[5]
                if not lv or (not rv and r==S) or lv*rv>0:
                    continue
                best[h] = max(best[h],low)
                if high-low<=tol:
                    records[h].append((high,Q,t,n,k,dl>0))
                    continue
            assert k<55,(Q,t,n,k)
            todo.extend(((2*n,k+1),(2*n+1,k+1)))
    point.cache_clear()
    cell.cache_clear()

for h in range(1,5):
    winners = [v for v in records[h] if v[0]>=best[h]]
    upper = max(v[0] for v in winners)
    print("degree",h,"max bracket / 10^9:",
          best[h]*10**9//SS,-((-upper*10**9)//SS),
          "max^2 < 16*degree:",upper**2 < 16*h*SS**2,
          "possible maximizers before reflection:",len(winners))
    for _,Q,t,n,k,pos in winners[:12]:
        print("  Q,t,n,k,positive (q in (n/2^k,(n+1)/2^k]):",Q,t,n,k,pos)
```
