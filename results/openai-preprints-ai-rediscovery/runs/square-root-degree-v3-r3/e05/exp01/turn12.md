```python
from fractions import Fraction as F
from itertools import combinations
from math import comb, sqrt
from random import Random
from time import monotonic
import numpy as np

# Search actual Boolean gates, not orbit relaxations. A legal trade is
# T <- T +/- W, where W is a product of at most d linear factors on
# disjoint variables. Factors are x, 1-x, x-y, or 1-x-y. W is ternary;
# checking its positive and negative supports guarantees the new table is
# Boolean. Paired factors can introduce two variables for one degree.
rng = Random(4121203)
grid = [F(1,8), F(3,16), F(1,4), F(9,32), F(5,16), F(3,8), F(7,16), F(1,2)]
start = monotonic()

def table(n, fn):
    return sum(int(fn(x)) << x for x in range(1 << n))

def grouped(t,x):
    return (t >> (9*(x&7).bit_count()+3*((x>>3)&3).bit_count()+((x>>5)&3).bit_count()))&1

def nine(x):
    p,t=(x>>7)&1,(x>>8)&1
    return p ^ grouped(0x9fc020100 if p==t else 0xfeed36805,(x&127)^(127*p))

seed = [(1,1,2), (3,3,0xe8), (3,5,0x7eeefac0), (3,6,0x7ff8eca8eac8e001),
        (5,7,table(7,lambda x:grouped(0xfeed36805,x))), (5,9,table(9,nine))]

def hull(pts):
    best={}
    for x,y,t in pts:
        if x not in best or y>best[x][0]:best[x]=y,t
    h=[]
    for x,(y,t) in sorted(best.items()):
        while len(h)>1:
            a,b,_=h[-2];c,e,_=h[-1]
            if (e-b)*(x-c)>(y-e)*(c-a):break
            h.pop()
        h.append((x,y,t))
    return h

def intersect(h,p):
    for (x,y,t),(u,v,s) in zip(h,h[1:]):
        if x<=p<=u:
            lam=(p-x)/(u-x)
            return y+lam*(v-y),(v-y)/(u-x),t,s,lam
    raise AssertionError("missing constant gates")

allrows={p:[] for p in grid}
for n,d,budget in [(8,3,35),(11,4,70),(12,5,70),(13,6,68)]:
    clock=monotonic()
    full=(1<<(1<<n))-1
    I=[full//((1<<(1<<i))+1) << (1<<i) for i in range(n)]
    shell=[table(n,lambda x:x.bit_count()==k) for k in range(n+1)]
    lows=[[w & ~s for w in shell[:-1]] for s in I]
    highs=[[w & s for w in shell[1:]] for s in I]
    powers={p:([p.numerator**j*(p.denominator-p.numerator)**(n-j) for j in range(n+1)],
               [p.numerator**j*(p.denominator-p.numerator)**(n-1-j) for j in range(n)])
            for p in grid}
    archive={}
    def addgate(t):
        if t in archive:return
        qs=[(t&w).bit_count() for w in shell]
        ds=[[(t&h).bit_count()-(t&l).bit_count() for h,l in zip(hh,ll)] for hh,ll in zip(highs,lows)]
        archive[t]={}
        for p,(u,v) in powers.items():
            b=p.denominator
            q=F(sum(j*k for j,k in zip(qs,u)),b**n)
            g=tuple(F(sum(j*k for j,k in zip(row,v)),b**(n-1)) for row in ds)
            archive[t][p]=(q,sum(map(abs,g)),g)
    addgate(0);addgate(full)
    for sd,k,t in seed:
        if sd<=d and k<=n:
            t*=full//((1<<(1<<k))-1)
            addgate(t);addgate(t^full)

    # Each descriptor is a product of factors. Generate every ordinary
    # codimension-d face at small arities, plus a random reservoir of
    # paired trades. Store probability and *all* derivative increments.
    descriptions=set()
    if comb(n,d)*2**d<=9000:
        for idx in combinations(range(n),d):
            for m in range(1<<d):
                descriptions.add(tuple((j,-1,(m>>h)&1) for h,j in enumerate(idx)))
    for _ in range(16000):
        k=d if rng.random()<.85 else rng.randint(1,d)
        r=min(n-k,k,rng.choice([0,0,0,1,1,2,2,3,4]))
        vs=rng.sample(range(n),k+r)
        z=[(j,-1,rng.randrange(2)) for j in vs[:k-r]]
        for a,b in zip(vs[k-r:k],vs[k:]):
            z.append((min(a,b),max(a,b),rng.randrange(2)))
        descriptions.add(tuple(sorted(z)))
    desc=sorted(descriptions)
    pos=[];neg=[];support=[]
    for factors in desc:
        u,v=full,0
        for i,j,typ in factors:
            if j<0:a,b=(I[i] if typ else full^I[i]),0
            elif typ:a,b=I[i]&~I[j],I[j]&~I[i]
            else:a,b=full^(I[i]|I[j]),I[i]&I[j]
            u,v=(u&a)|(v&b),(u&b)|(v&a)
        pos.append(u);neg.append(v);support.append(u|v)
    response={}
    def arrays(p):
        if p in response:return response[p]
        x=float(p)
        Q=np.ones(len(desc)); G=np.zeros((len(desc),n))
        for h,factors in enumerate(desc):
            for i,j,f in factors:
                if j<0:
                    val,di,dj=(x,1,0) if f else (1-x,-1,0)
                else:
                    val,di,dj=(0,1,-1) if f else (1-2*x,-1,-1)
                G[h]*=val
                G[h,i]+=Q[h]*di
                if j>=0:G[h,j]+=Q[h]*dj
                Q[h]*=val
        response[p]=Q,G
        return Q,G

    walks=accepted=0
    bests={}
    while monotonic()-clock<budget and monotonic()-start<275:
        p=grid[walks%len(grid)]
        hh=hull((v[p][0],v[p][1],t) for t,v in archive.items())
        gain,slope,left,right,lam=intersect(hh,p)
        if walks%5!=4:t=rng.choice([left,right])
        else:t=rng.choice(list(archive))
        q0,m0,grad=archive[t][p]
        direction=np.array([1 if a>0 else -1 if a<0 else rng.choice([-1,1]) for a in grad])
        if rng.random()<.3:
            for i in range(n):
                if rng.random()<.18:direction[i]*=-1
        slope=float(slope)*rng.uniform(.8,1.2)+rng.uniform(-.35,.35)
        Q,G=arrays(p)
        delta=(np.sum(G*direction[None,:],axis=1)-slope*Q).tolist()
        value=best=float(sum(a*int(s) for a,s in zip(grad,direction)))-slope*float(q0)
        record=t
        tabu=[]
        for step in range(120):
            cutoff=-1e100
            move=None
            heat=.10*(1-step/120)**2+.001
            for j in rng.choices(range(len(desc)),k=220):
                if j in tabu:continue
                on=t&support[j]
                if on==neg[j]:dy=delta[j]
                elif on==pos[j]:dy=-delta[j]
                else:continue
                quality=dy+heat*rng.random()
                if quality>cutoff:cutoff,move,inc=quality,j,dy
            if move is None:continue
            if inc < -2*heat and step%9:continue
            t^=support[move];value+=inc;accepted+=1
            tabu=(tabu+[move])[-9:]
            if value>best+1e-10:best,record=value,t
        for gate in (record,t):
            addgate(gate);addgate(gate^full)
        walks+=1
    for p in grid:
        pts=[(v[p][0],v[p][1],(n,t)) for t,v in archive.items()]
        allrows[p]=hull(allrows[p]+pts)
        g,s,l,r,lam=intersect(allrows[p],p)
        bests[p]=(g,lam,l,r)
    p=max(bests,key=lambda p:bests[p][0])
    g,lam,l,r=bests[p]
    print("degree cap",d,"arity",n,"trades",len(desc),"walks",walks,"accepted moves",accepted,
          "actual gates",len(archive),"best stationary gain",g,"at",p,
          "ratio",float(g)/sqrt(d),"right selector weight",lam,flush=True)
    print("all cumulative gains",[(str(p),round(float(bests[p][0]),6)) for p in grid],flush=True)
    if g*g>d:
        print("STRICT WITNESS: (arity, truth table), least significant bit is zero input",
              (l[0],hex(l[1])),(r[0],hex(r[1])),flush=True)
        break
```
