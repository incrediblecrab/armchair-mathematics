```python
from math import comb
from itertools import product
from functools import lru_cache

weights = [[comb(12-j,k-j) if j <= k else 0 for j in range(5)] for k in range(13)]
profiles = []
for a,u,v,w,z in product(range(2),range(13),range(67),range(13),range(2)):
    b,c = u-12*a,v-11*u+66*a
    R,T = z-a-b-c,12*z-w-b-2*c
    Q = (a,b,c,4*R-T,T-3*R)
    if all(0 <= sum(x*y for x,y in zip(Q,weights[k])) <= comb(12,k) for k in range(3,11)):
        profiles.append(Q)

# All interval bounds below are integers scaled by S, or by S² for slopes.
K = 50
S = 1 << K
SS = S*S
eps = SS//100000
def enclosure(co,p,r):
    lo = hi = co[-1]*S
    for v in co[-2::-1]:
        lo,hi = ((lo*(p if lo>=0 else r)) >> K)+v*S, -((-hi*(r if hi>=0 else p)) >> K)+v*S
    return lo,hi

best = upper = 0
witness = None
unresolved = []
totals = []
for t in range(1,17):
    m = t-1
    dc = 16*comb(15,m)
    peakhi = -((-S*dc*m**m*(15-m)**(15-m))//15**15)
    @lru_cache(None)
    def point(n,k):
        if k and not n%2:
            return point(n//2,k-1)
        d = 1 << k
        N = sum(comb(16,i)*n**i*(d-n)**(16-i) for i in range(t,17))
        D = d**16
        E = dc*n**m*(d-n)**(15-m)*S
        # Linear form in Q's coefficients for the exact sign of Q(B(q))-q.
        form = tuple(d*N**j*D**(4-j) for j in range(5))+(n*D**4,)
        return (N*S//D,-((-N*S)//D),E//d**15,-((-E)//d**15),form)
    @lru_cache(None)
    def cell(n,k):
        a,b = point(n,k),point(n+1,k)
        d = 1 << k
        return (n*(S>>k),(n+1)*(S>>k),a[0],b[1],min(a[2],b[2]),
                peakhi if 15*n <= m*d <= 15*(n+1) else max(a[3],b[3]),a[4],b[4])
    roots = visits = 0
    for Q in profiles:
        deriv = tuple(i*Q[i] for i in range(1,5))
        todo = [(0,0)]
        while todo:
            n,k = todo.pop()
            visits += 1
            q,r,p,s,bl,bh,A,B = cell(n,k)
            yl,yh = enclosure(Q,p,s)
            if yl>r or yh<q:
                continue
            dl,dh = enclosure(deriv,p,s)
            dl,dh = dl*(bl if dl>=0 else bh),dh*(bh if dh>=0 else bl)
            if dh<SS or dl>SS:
                # Strict monotonicity; count roots in (left,right], except q=1.
                lval = sum(Q[i]*A[i] for i in range(5))-A[5]
                rval = sum(Q[i]*B[i] for i in range(5))-B[5]
                if not lval or (not rval and r==S) or lval*rval>0:
                    continue
                low,high = max(0,dl,-dh),max(-dl,dh)
                if low>best:
                    best,witness = low,(Q,t,n,k)
                if high<=best+eps:
                    roots += 1
                    upper = max(upper,high)
                    continue
            if k==28:
                unresolved.append((Q,t,n,k,dl/SS,dh/SS))
            else:
                todo.extend([(2*n+1,k+1),(2*n,k+1)])
    totals.append(roots)
    print("t",t,"isolated roots",roots,"cells",visits,flush=True)
    point.cache_clear()
    cell.cache_clear()
print("profiles",len(profiles),"total isolated",sum(totals),"unresolved",len(unresolved),unresolved[:5])
print("lower and upper for max over isolated roots, in millionths:",
      (best*10**6)//SS,-((-upper*10**6)//SS))
print("lower-bound witness (coeffs,t,n,k; q in (n/2^k,(n+1)/2^k]):",witness)
```
