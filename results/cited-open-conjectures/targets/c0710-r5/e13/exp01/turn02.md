```python
from math import comb, gcd, isqrt
from collections import Counter, defaultdict
from bisect import bisect_right

def b(m):
    x=3*m-(1 if m%2==0 else 2)
    return (x*x-1)//24

def guaranteed(m,L):
    B=1+(b(m)-1)//(L+1)
    k,r=divmod(m,B)
    return max(B*comb(k,2)+k*r,m-B)

# The preceding projection bounds successively give m<=256,128,64.
ms=range(13,65)
limits={m:(b(m)-1 if m<24 else next(L for L in range(513) if guaranteed(m,L)>=257)) for m in ms}
L=max(limits.values())
W=b(64)-1
K=L*L
omega=bytearray(K+1)
for p in range(2,K+1):
    if not omega[p]:
        for n in range(p,K+1,p):
            omega[n]+=1

# A nonzero coefficient can have at most six distinct prime divisors.
assert max(omega)==6
groups=defaultdict(list)
for n in range(1,4*W+1):
    groups[omega[n]].append(n)
cache={}
def ds(n):
    if n not in cache:
        d=defaultdict(list)
        for t in range(1,isqrt(n)+1):
            if n%t==0:
                u=n//t
                if omega[t]>=3: d[omega[t]].append(t)
                if u!=t and omega[u]>=3: d[omega[u]].append(u)
        cache[n]=d
    return cache[n]

counts=Counter()
seeds=set()
def accept(k1,l1,k2,l2,P,C,A,D,branch):
    if gcd(P,C)!=1: return
    counts[branch,"coprime"]+=1
    g1,g2=k1*l1,k2*l2
    fourH=(A//C)*P+(D//P)*C-2*(g2-g1)
    if fourH%4: return
    H=fourH//4
    span=max(g1,H+g2)-min(0,H)
    G=max(g1,g2)
    if span>W: return
    eligible=tuple(m for m in ms if span<b(m) and G<=limits[m])
    if not eligible: return
    counts[branch,"span"]+=1
    T=P*C
    c=1 if T%2 else 2
    q=c*c*T
    z1=c*abs(k1*P-l1*C)
    z2=c*abs(k2*P-l2*C)
    if z1%2 or z2%2 or gcd(z1//2,q)!=1: return
    u=z1//2
    assert (z2//2)**2-u*u==q*H
    counts[branch,"unit"]+=1
    seeds.add((q,u))

# Nonzero A,D: order the two pairs by k. Test both signs of D.
for k2 in range(2,L+1):
    for k1 in range(1,k2):
        A=k2*k2-k1*k1
        wa=omega[A]
        if wa<3: continue
        ca=ds(A)
        for l2 in range(1,L//k2+1):
            for l1 in range(1,L//k1+1):
                D=l2*l2-l1*l1
                if not D or wa+omega[abs(D)]<9: continue
                pb=ds(abs(D))
                for wc,cs in ca.items():
                    for P in pb.get(9-wc,()):
                        for C in cs:
                            accept(k1,l1,k2,l2,P,C,A,D,"nonzero")

# Up to exchanging P and C, the one-zero branch is A=0,D>0.
# DC=2MP implies C <= (4W-2g1-2g2)/(D/P).
for l2 in range(2,L+1):
    for l1 in range(1,l2):
        D=l2*l2-l1*l1
        if omega[D]<3: continue
        for wp,ps in ds(D).items():
            cs=groups[9-wp]
            if not cs: continue
            for P in ps:
                d=D//P
                for k in range(1,L//l2+1):
                    cap=(4*W-2*k*(l1+l2))//d
                    for i in range(bisect_right(cs,cap)):
                        accept(k,l1,k,l2,P,cs[i],0,D,"one-zero")
# Both coefficients zero identify the same unordered root pair.
print("full-split L,W; branch counts; distinct seeds:", L,W,sorted(counts.items()),len(seeds),flush=True)

best=None
for q,u in sorted(seeds):
    a=u*u
    hits=[]
    for j in range(max(-W,-(a//q)),W+1):
        v=a+j*q
        x=isqrt(v)
        if x*x==v: hits.append((j,x))
    for m in ms:
        for i in range(len(hits)-m+1):
            block=hits[i:i+m]
            if not block[0][0]<=0<=block[-1][0]: continue
            span=block[-1][0]-block[0][0]
            key=(span-b(m),m,span,q,block[0][1])
            if best is None or key<best: best=key
            if span<b(m):
                print("WIN",m,q,block[0][1]**2,b(m),span,[x for _,x in block],flush=True)
                raise SystemExit
print("least excess for an observed block of 13..64 containing seed in +/-W (None if absent):",best)
```
