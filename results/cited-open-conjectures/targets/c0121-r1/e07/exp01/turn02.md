```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from math import comb
from fractions import Fraction
from random import Random
from time import monotonic

# A_i=3i, u_i=3i+1, v_i=3i+2, cyclically. x_i=p(A_i,A_{i+1}),
# z=p(A_0,A_2), w_i=p(A_i,v_i). Project each endpoint to A_i (L)
# or A_{i+1} (R). Ptolemy gives the endpoint weights, divided by x_i:
# u_i: ((1+x_i)/w_i,1); v_i: (1,w_i).
# A mask-zero peripheral is simply p(u_i,A_{i+1})=(1+x_i)/w_i.
rng=Random(820209)
sgn=(1,-1,1,-1)

@cache
def side(i,n,mark,L,Y):
    # L,Y = numbers of left projections at source and destination.
    # RL is forbidden (coincident core vertices); LL,LR,RR counts follow.
    if not 0<=Y<=L<=n: return None
    W=comb(n,L)*comb(L,Y)
    rr=n-L
    split=(((0,W),) if not mark else
           tuple((bit,v) for bit,v in ((0,W*L//n),(1<<i,W*rr//n)) if v))
    return (Y if i==0 else rr if i==3 else 0,
            L-Y if i%2 else 0,split)

@cache
def central(d,c,L,Y):
    out=[]
    for ll in range(max(0,L+Y-c),min(L,Y)+1):
        lr=L-ll; rr=c-L-Y+ll
        W=comb(c,L)*comb(L,ll)*comb(c-L,Y-ll)
        # For d=1 LR gives x_0 and LL the odd diagonal.
        # For d=0 RR gives the odd diagonal; no outcome gives x_0.
        out.append((lr if d else 0,ll if d else rr,W))
    return out

@cache
def high(i,n,mark,d,c,s,t):
    # The central chord has one endpoint incident with each high side.
    out=[]
    for k in range(c+1):
        v=side(i,n,mark,s-k if d else s,t if d else t-k)
        if v is not None: out.append((k,v))
    return out

@cache
def bitsprod(A,B):
    return tuple((i|j,v*w) for i,v in A for j,w in B)

def params(d,m,r):
    a,b,c=r
    mark=tuple((m>>i)&1 for i in range(4))
    n=tuple(x+y for x,y in zip((1,a,1,b),mark))
    deg=tuple(n[i]+n[i-1]+c*(i%2==d) for i in range(4))
    return mark,n,deg

def conditional(d,m,r,K):
    # K_i is total L projections among chord endpoints at wing i.
    # Thus exponent(w_i)=2*mark_i-1-K_i, even when a marked v_i
    # projects right. Store that right projection in bit i.
    mark,n,deg=params(d,m,r); c=r[2]
    baseW=tuple(2*mark[i]-1-K[i] for i in range(4))
    s=[K[i]+deg[i-1]-K[i-1] for i in range(4)]
    assert (s[0]+s[2]-s[1]-s[3])%2==0
    z=(s[0]+s[2]-s[1]-s[3])//2
    # Once the odd diagonal is expanded, h=core exponent of x_0 fixes
    # all core exponents by their vertex degrees. Subtract endpoint denominators.
    b0=(0,s[1],s[2]-z-s[1],s[3]-s[2]+z+s[1])
    base=tuple(b0[i]-deg[i] for i in range(4))
    raw=defaultdict(int)
    for L0 in range(n[0]+1):
        for Y0 in range(L0+1):
            x0,j0,B0=side(0,n[0],mark[0],L0,Y0)
            for L2 in range(n[2]+1):
                for Y2 in range(L2+1):
                    x2,j2,B2=side(2,n[2],mark[2],L2,Y2)
                    lowbits=bitsprod(B0,B2)
                    H1=high(1,n[1],mark[1],d,c,K[1]-Y0,K[2]-L2)
                    H3=high(3,n[3],mark[3],d,c,K[3]-Y2,K[0]-L0)
                    for k1,(x1,j1,B1) in H1:
                        for k3,(x3,j3,B3) in H3:
                            splits=bitsprod(lowbits,bitsprod(B1,B3))
                            for xc,jc,wc in central(d,c,k1 if d else k3,k3 if d else k1):
                                x=x0+x1+x2+x3+xc; j=j0+j1+j2+j3+jc
                                for mask,v in splits: raw[mask,x,j]+=v*wc
    G=defaultdict(int)
    for (mask,x,j),v in raw.items():
        # Expand every p(A_1,A_3)^j=(x_0*x_2+x_1*x_3)^j/z^j.
        for t in range(j+1): G[mask,x+t]+=v*comb(j,t)
    blocks=[]
    for (mask,h),v in G.items():
        k=tuple(-baseW[i]+((mask>>i)&1) for i in range(4))
        assert min(k)>=0
        origin=tuple(base[i]+sgn[i]*h for i in range(4))
        blocks.append((h,origin,k,v))
    return z,baseW,blocks

@cache
def binrow(n):
    return tuple(comb(n,k) for k in range(n+1))

def fullrow(B,j,alpha):
    row=defaultdict(int); heights=defaultdict(set)
    for h,o,k,v in B:
        for i in range(4):
            if i==j: continue
            t=alpha[i]-o[i]
            if not 0<=t<=k[i]: break
            v*=binrow(k[i])[t]
        else:
            for t,w in enumerate(binrow(k[j])):
                q=o[j]+t
                row[q]+=v*w
                heights[q].add(h)
    assert row
    q0=min(row)
    return q0,tuple(row[q] for q in range(q0,max(row)+1)),max(map(len,heights.values()))

def drawK(d,m,r):
    _,n,_=params(d,m,r)
    K=[0]*4
    for i in range(4):
        for _ in range(n[i]):
            rr=rng.randrange(3)
            K[i]+=rr!=2
            K[(i+1)%4]+=rr==0
    for _ in range(r[2]):
        K[d]+=rng.getrandbits(1)
        K[d+2]+=rng.getrandbits(1)
    return tuple(K)

# Independently reproduce the previously printed direct-Ptolemy baseline.
z,w,B=conditional(0,0,(1,2,4),(7,2,4,2))
q0,row,mh=fullrow(B,0,(0,-1,-3,2))
assert (z,w,q0,row)==(3,(-8,-3,-5,-3),-6,(450,4050,16200,37800,56700,56700,37800,16200,4050,450))
print("Ptolemy baseline reproduced",flush=True)

powers=(1,2,4,8)
distinct=list(permutations(powers,3))
repeated=[r for r in product(powers,repeat=3) if len(set(r))==2]
groups=[[(d,m,r) for d,m,r in product(range(2),range(16),R)] for R in (distinct,repeated)]
for group in groups: rng.shuffle(group)
start=monotonic(); stats=Counter(); best=None; bestmixed=None; fail=None
for gi,group in enumerate(groups):
    for d,m,r in group:
        if monotonic()-start>235: break
        stats["power/cluster cases"]+=1
        stats["all distinct cases"]+=gi==0
        seen=set()
        for attempt in range(3):
            K=drawK(d,m,r)
            if K in seen: continue
            seen.add(K)
            z,w,B=conditional(d,m,r,K)
            assert B
            stats["conditioned w fibers"]+=1
            sampled=set()
            for rep in range(5):
                h,o,k,v=rng.choice(B)
                alpha=tuple(o[i]+(rng.getrandbits(k[i]).bit_count() if rep%2==0
                                   else rng.randrange(k[i]+1)) for i in range(4))
                for j in range(4):
                    fixed=alpha[:j]+(None,)+alpha[j+1:]
                    if (j,fixed) in sampled: continue
                    sampled.add((j,fixed))
                    q0,row,nh=fullrow(B,j,alpha)
                    stats["sampled full rows"]+=1
                    stats["rows mixing h at same q"]+=nh>1
                    stats["interior positions"]+=max(0,len(row)-2)
                    stats["max row length"]=max(stats["max row length"],len(row))
                    stats["max h at same q"]=max(stats["max h at same q"],nh)
                    mode=row.index(max(row))
                    witness=(d,m,r,j,fixed+(z,)+w,q0,row)
                    if any(row[t]>row[t+1] for t in range(mode)) or any(
                            row[t]<row[t+1] for t in range(mode,len(row)-1)):
                        fail=("nonunimodal",witness); break
                    for t in range(1,len(row)-1):
                        num=row[t]**2; den=row[t-1]*row[t+1]
                        if num<den:
                            fail=("midpoint deficit",q0+t,witness); break
                        if den and (best is None or num*best[1]<best[0]*den):
                            best=(num,den,q0+t,witness,nh)
                        if nh>1 and den and (bestmixed is None or num*bestmixed[1]<bestmixed[0]*den):
                            bestmixed=(num,den,q0+t,witness,nh)
                    if fail: break
                if fail: break
            if fail: break
        if fail: break
    if fail or monotonic()-start>235: break
print("exact grid statistics",dict(stats))
print("failure",fail)
for label,b in (("minimum",best),("minimum among mixed rows",bestmixed)):
    if b: print(label,Fraction(b[0],b[1]),"at",b[2],"witness",b[3],"max distinct h",b[4])
```
