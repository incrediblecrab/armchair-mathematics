```python
from math import floor, isqrt, sqrt
from collections import Counter
import numpy as np

# Superset of all unscreened placements from turn 9: (q, xmax, ymax, smax).
limits = [(2,12,6,3), (3,13,6,3), (4,13,7,3), (5,10,5,1)]
D = 1 << 20
D2 = D*D
wt = [isqrt(D2//max(1,d)) for d in range(512)]

def splits(n,k):
    if k == 1:
        yield (n,)
    else:
        for t in range(n+1):
            for tail in splits(n-t,k-1):
                yield (t,)+tail

# Placement types: clique has a left leaves and c-a right leaves.
# I=(LL,LR,RR) counts matched pairs outside the clique.
# J=(LL,LR,RL,RR) counts pairs ordered from clique to nonclique.
# Aggregate all placements with the same counts, not necessarily
# distinct up to isomorphism. The two endpoints of a repeated matching
# type have separate cells even when attached to the same hub.
def check(x,y,s,h,c,a,I,J):
    i,j = sum(I),sum(J)
    ca = (a,c-a)
    jc = (J[0]+J[1],J[2]+J[3])
    mt = (2*I[0]+I[1]+J[0]+J[2],2*I[2]+I[1]+J[1]+J[3])
    private = (x-s-ca[0]-mt[0], y-s-ca[1]-mt[1])
    if min(*private,ca[0]-jc[0],ca[1]-jc[1]) < 0:
        return
    if not (s or h or a*(c-a) or I[1] or J[1] or J[2]):
        return
    deg = (x+h,y+h)
    edge = Counter()
    if h: edge[deg[0]*deg[1]] += 1
    for side in range(2):
        for count,d in ((s+mt[side],2),(private[side],1),
                        (ca[side]-jc[side],c),(jc[side],c+1)):
            if count: edge[d*deg[side]] += count
    for count,d in ((j*(j-1)//2,(c+1)**2),((c-j)*(c-j-1)//2,c*c),
                    (j*(c-j),c*(c+1)),(i,4),(j,2*(c+1))):
        if count: edge[d] += count
    n,m = x+y-s+2,x+y+h+i+j+c*(c-1)//2
    assert sum(edge.values()) == m
    r0=r1=0
    for d,e in edge.items():
        w=(D*e)**2
        t=isqrt(w//d)
        r0+=t; r1+=t+(d*t*t!=w)
    trace=(2*m+n)*D2

    # Cheap rigorous screens before building the full quotient.
    disc=isqrt(((x-y)**2+4*s*s)*D2)
    sig2=((x+y)*D2+disc*D)//2
    spread=r0*r0+(s-2*(x+y)-c*(c-1)-2*(i+j+h))*D2+disc*D
    plus=max(isqrt(sig2)+D,c*D)
    minus=max(0,isqrt(max(0,x-a-I[0])*D2)-D,
              isqrt(max(0,y-(c-a)-I[2])*D2)-D,
              isqrt(max(0,sig2-max(ca)*D2))-2*D)
    if 25*max(spread,r0*r0+plus*plus+minus*minus-trace)>16*D2:
        return "screen"

    sz=[1,1]; hubs=[(),()]; mark=[0,0]; pairs=[]
    def add(k,H,cl=0):
        if k:
            sz.append(k); hubs.append(H); mark.append(cl)
            return len(sz)-1
    add(s,(0,1))
    for v in range(2):
        add(private[v],(v,))
        add(ca[v]-jc[v],(v,),1)
    for k,(u,v),cl in [(k,uv,0) for k,uv in zip(I,((0,0),(0,1),(1,1)))]+[
            (k,uv,1) for k,uv in zip(J,((0,0),(0,1),(1,0),(1,1)))]:
        if k:
            pairs.append((add(k,(u,),cl),add(k,(v,))))
    b=len(sz)
    Q=[[0]*b for _ in sz]
    Q[0][1]=Q[1][0]=h
    for t in range(2,b):
        for v in hubs[t]: Q[t][v],Q[v][t]=1,sz[t]
        if mark[t]:
            for u in range(2,b):
                if mark[u]: Q[t][u]=sz[u]-(t==u)
    for t,u in pairs: Q[t][u]=Q[u][t]=1
    paired={v for pair in pairs for v in pair}
    single=[(sz[t]-1,-mark[t]) for t in range(2,b) if t not in paired and sz[t]>1]
    double=[(sz[t]-1,-mark[t]) for t,u in pairs if sz[t]>1]
    assert b+sum(k for k,_ in single)+2*sum(k for k,_ in double)==n
    assert sum(sz[t]*sum(Q[t]) for t in range(b))==2*m
    S=np.asarray(sz,dtype=float)
    ev=list(np.linalg.eigvalsh(np.asarray(Q)*np.sqrt(S[:,None]/S[None,:])))
    for k,v in single: ev.extend([v]*min(2,k))
    for k,v in double:
        for z in ((v-sqrt(v*v+4))/2,(v+sqrt(v*v+4))/2):
            ev.extend([z]*min(2,k))
    ev.sort()
    def above(u):
        A=[[(u if t==z else 0)-D*Q[t][z] for z in range(b)] for t in range(b)]
        prev,neg=1,0
        for t in range(b):
            p=A[t][t]
            assert p
            neg+=(p<0)!=(prev<0)
            for z in range(t+1,b):
                row=A[z]; f=row[t]
                for w in range(t+1,b):
                    row[w]=(p*row[w]-f*A[t][w])//prev
            prev=p
        for k,v in single: neg+=k*(D*v>u)
        for k,v in double:
            first=u-D*v
            det=first*u-D2
            neg+=k*(int(first<0)+int((first<0)!=(det<0)))
        return neg
    def bracket(val,rank):
        l=2*floor((D*val-1)/2)+1
        u=l+2
        while above(l)<rank: l-=2
        while above(u)>=rank: u+=2
        return l,u
    def square(B):
        l,u=(v+D for v in B)
        return (0 if l<=0<=u else min(l*l,u*u)),max(l*l,u*u)
    P,N=square(bracket(ev[-1],1)),square(bracket(ev[0],n))
    fl=r0*r0+P[0]+N[0]-trace
    fu=r1*r1+P[1]+N[1]-trace
    if 25*fl>16*D2: return "inertia"
    l,u=bracket(ev[-2],2)
    return (n,m,(fl,fu,D2),(r0-D-u,r1-D-l,D),tuple(sorted(edge.items())))

exceptions=[]
grand=Counter()
for q,X,Y,S in limits:
    counts=Counter()
    for c in range(2,q+1):
        for a in range(c+1):
            for I in splits(q-c,3):
                for j in range(c+1):
                    for J in splits(j,4):
                        if J[0]+J[1]>a or J[2]+J[3]>c-a: continue
                        la=a+2*I[0]+I[1]+J[0]+J[2]
                        lb=c-a+2*I[2]+I[1]+J[1]+J[3]
                        for s in range(S+1):
                            for y in range(s+lb,Y+1):
                                for x in range(max(y,s+la,1),X+1):
                                    for h in range(2):
                                        par=(x,y,s,h,c,a,I,J)
                                        r=check(*par)
                                        if r is None: continue
                                        if isinstance(r,str): counts[r]+=1
                                        else:
                                            counts["exception"]+=1
                                            exceptions.append((par,r))
    grand.update(counts)
    print("q",q,dict(counts),flush=True)
print("totals",dict(grand))
print("exceptions (profile, n,m, F interval, #643 gap interval, degree-product counts):")
for row in exceptions: print(row)
```
