```python
from collections import Counter
from math import floor, isqrt, sqrt
from random import Random
import numpy as np

# (a,b,s,h,u,v,i,j,k): a,b private leaves; s shared leaves; hub edge h.
# One clique contains u left and v right private leaves. Cross-matching
# counts are i (unmarked/unmarked), j (marked/unmarked), k (unmarked/marked).
# A marked/marked matching edge is already in the clique.
def connected(P):
    a,b,s,h,u,v,i,j,k = P
    return a+b+s > 0 and bool(s or h or i+j+k or u*v)

def model(P):
    a,b,s,h,u,v,i,j,k = P
    sizes, hubs, marks, pairs = [], [], [], []
    def add(z, H=(), mark=0):
        assert z >= 0
        if z:
            sizes.append(z); hubs.append(H); marks.append(mark)
            return len(sizes)-1
    add(1); add(1); add(s,(0,1))
    add(a-u-i-k,(0,)); add(u-j,(0,),1)
    add(b-v-i-j,(1,)); add(v-k,(1,),1)
    for count, lmark, rmark in ((i,0,0),(j,1,0),(k,0,1)):
        if count:
            pairs.append((add(count,(0,),lmark), add(count,(1,),rmark)))
    N = len(sizes)
    Q = [[0]*N for _ in sizes]
    Q[0][1] = Q[1][0] = h
    for t,H in enumerate(hubs):
        for hub in H:
            Q[t][hub],Q[hub][t] = 1,sizes[t]
        if marks[t]:
            for z in range(N):
                if marks[z]:
                    Q[t][z] = sizes[z]-(z==t)
    for t,z in pairs:
        Q[t][z] = Q[z][t] = 1
    paired = {t for pair in pairs for t in pair}
    singles = [(sizes[t]-1,-marks[t]) for t in range(N)
               if sizes[t]>1 and t not in paired]
    doubles = [(sizes[t]-1,-marks[t],-marks[z]) for t,z in pairs if sizes[t]>1]
    d = list(map(sum,Q))
    edges = Counter()
    for t in range(N):
        for z in range(t,N):
            e = sizes[t]*Q[t][z]//(1+(t==z))
            if e: edges[d[t]*d[z]] += e
    n,m = sum(sizes),sum(edges.values())
    assert m == a+b+2*s+h+i+j+k+(u+v)*(u+v-1)//2
    assert n == N+sum(w for w,x in singles)+2*sum(w for w,x,y in doubles)
    S = np.array(sizes,dtype=float)
    ev = list(np.linalg.eigvalsh(np.array(Q)*np.sqrt(S[:,None]/S[None,:])))
    for w,x in singles:
        ev.extend([x]*min(w,2))
    for w,x,y in doubles:
        for t in (-1,1):
            ev.extend([(x+y+t*sqrt((x-y)**2+4))/2]*min(w,2))
    ev.sort()
    return Q,singles,doubles,edges,n,m,(ev[-1],ev[0],ev[-2])

def certify(P):
    Q,singles,doubles,edges,n,m,est = model(P)
    N = len(Q)
    for bits in (20,36,56):
        D = 1<<bits
        cache = {}
        def above(t):
            if t in cache: return cache[t]
            u = 2*t+1
            A = [[(u if z==w else 0)-D*Q[z][w] for w in range(N)] for z in range(N)]
            prev,neg = 1,0
            for z in range(N):
                pivot = A[z][z]
                assert pivot
                neg += (pivot<0)!=(prev<0)
                for w in range(z+1,N):
                    f,row = A[w][z],A[w]
                    for q in range(z+1,N):
                        row[q] = (pivot*row[q]-f*A[z][q])//prev
                prev = pivot
            for mult,x in singles:
                neg += mult*(D*x>u)
            for mult,x,y in doubles:
                first = u-D*x
                det = first*(u-D*y)-D*D
                neg += mult*(int(first<0)+int((first<0)!=(det<0)))
            cache[t] = neg
            return neg
        def bracket(x,rank):
            lo = floor((D*x-1)/2); hi = lo+1
            step = 1
            while above(lo)<rank:
                lo -= step; step *= 2
            step = 1
            while above(hi)>=rank:
                hi += step; step *= 2
            while hi-lo>1:
                mid = (lo+hi)//2
                if above(mid)>=rank: lo=mid
                else: hi=mid
            return 2*lo+1,2*hi+1
        def square(I):
            l,u = (D+x for x in I)
            return 0 if l<=0<=u else min(l*l,u*u), max(l*l,u*u)
        r0=r1=0
        for d,e in edges.items():
            w=(D*e)**2
            v=isqrt(w//d)
            r0+=v; r1+=v+(d*v*v!=w)
        L,B = square(bracket(est[0],1)),square(bracket(est[1],n))
        C = (2*m+n)*D*D
        F = (r0*r0+L[0]+B[0]-C,r1*r1+L[1]+B[1]-C,D*D)
        if F[0]>0: return "strong pass",F,None
        if F[1]<0:
            z,w=bracket(est[2],2)
            gap=r0-D-w,r1-D-z,D
            if gap[0]>0: return "strong fail only",F,gap
            if gap[1]<0: return "#643 FAIL",F,gap
    return "unresolved",F,None

small=set()
for a in range(5):
    for b in range(a,5):
        for u in range(a+1):
            for v in range(b+1):
                for j in range(min(u,b-v)+1):
                    for k in range(min(a-u,v)+1):
                        for i in range(min(a-u-k,b-v-j)+1):
                            for s in range(3):
                                for h in range(2):
                                    P=(a,b,s,h,u,v,i,j,k)
                                    if connected(P): small.add(P)

large=set()
for a in (8,16,64,256,4096,2**20,2**30):
    for b in (0,1,a//2,a-1,a,a+1,2*a):
        for s in (0,1,2,a//2,a):
            for h in range(2):
                configs={(0,0,0,0,0),(0,0,min(a,b),0,0),
                         (a,b,0,0,0),(a,0,0,min(a,b),0),
                         (a,min(b,1),0,0,0),(1,min(b,1),0,0,0)}
                for u,v in ((isqrt(a),isqrt(b)),(a//2,b//2),(a-1,max(0,b-1))):
                    j,k = min(u,b-v),min(a-u,v)
                    configs.add((u,v,0,0,0))
                    configs.add((u,v,min(a-u-k,b-v-j),j,k))
                for u,v,i,j,k in configs:
                    P=(a,b,s,h,u,v,i,j,k)
                    if connected(P): large.add(P)
rng=Random(643)
for _ in range(1600):
    a,b=(rng.randrange(1,2**rng.randrange(2,30)) for _ in range(2))
    u,v=rng.randrange(a+1),rng.randrange(b+1)
    j,k=rng.randrange(min(u,b-v)+1),rng.randrange(min(a-u,v)+1)
    i=rng.randrange(min(a-u-k,b-v-j)+1)
    P=(a,b,rng.choice((0,1,rng.randrange(max(a,b)+1))),rng.randrange(2),u,v,i,j,k)
    if connected(P): large.add(P)

for title,grid in (("exhaustive small",small),("large structured and seeded",large)):
    counts,weak,out=Counter(),[],[]
    for P in sorted(grid):
        label,F,gap=certify(P)
        counts[label]+=1
        weak.append((F[1]/F[2],P,F))
        if label!="strong pass": out.append((P,label,F,gap))
    print(title,dict(counts))
    print("lowest upper endpoints for R^2-T:",sorted(weak)[:4])
    print("nonpasses:",out[:10])
```
