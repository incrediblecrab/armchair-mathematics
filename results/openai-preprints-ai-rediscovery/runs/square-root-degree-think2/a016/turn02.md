```python
import itertools, math, random, time
from collections import Counter
import numpy as np
from scipy.optimize import minimize
from threadpoolctl import threadpool_limits

# Exact Walsh numerators. Split (i,j) by decoding them from three signs:
# x'_i=(x_i+x_j+(1-x_i*x_j)*x_k)/2,
# x'_j=(x_i+x_j-(1-x_i*x_j)*x_k)/2.
# Their product is still x_i*x_j. Thus only antisymmetric coefficient
# differences can raise degree. Also test a reflection before the split.
rng = random.Random(731193)
start = time.monotonic()
stop = start + 255
best = {}
seenopt = set()
counts = Counter()
hit = None

def clean(p, D, hist):
    p = {s:c for s,c in p.items() if c}
    g = math.gcd(D, *p.values())
    p = {s:c//g for s,c in p.items()}
    D //= g
    used = 0
    for s in p: used |= s
    ix = [i for i in range(used.bit_length()) if used>>i & 1]
    if len(ix) < used.bit_length():
        gaps = [i for i in range(used.bit_length()) if not (used>>i & 1)]
        for k in reversed(gaps):
            lower = (1<<k)-1
            p = {(s&lower)|((s>>(k+1))<<k):c for s,c in p.items()}
    n = len(ix)
    neg = sum(1<<i for i in range(n) if p.get(1<<i,0)<0)
    if neg:
        p = {s:(-c if (s&neg).bit_count()%2 else c) for s,c in p.items()}
    assert all(s.bit_count()%2 for s in p)
    assert sum(c*c for c in p.values()) == D*D
    return (p,D,n,max(s.bit_count() for s in p),hist)

def mass(t):
    p,D,n,_,_ = t
    return sum(p.get(1<<i,0) for i in range(n))/D

def fp(t):
    p,D,n,d,_ = t
    a = tuple(sorted(p.get(1<<i,0) for i in range(n)))
    return (D,n,d,a,tuple(sorted(Counter((s.bit_count(),abs(c)) for s,c in p.items()).items())))

def fwht(v):
    u = list(v)
    k = 1
    while k < len(u):
        for i in range(0,len(u),2*k):
            for j in range(i,i+k):
                a,b=u[j],u[j+k]
                u[j],u[j+k]=a+b,a-b
        k*=2
    return u

def table(v,name):
    n = (len(v)-1).bit_length()
    w = fwht(v)
    p = {(s if s.bit_count()%2 else s|(1<<n)):c for s,c in enumerate(w) if c}
    return clean(p,len(v),(name,))

def pack(w):
    n = 2*w-1
    D = 2**(w-1)
    p = Counter({1<<n:D})
    for i in range(n):
        S = sum(1<<((i+j)%n) for j in range(w))
        t=S
        while True:
            s = t if t.bit_count()%2 else t|(1<<n)
            p[s] -= (-1)**((t & ~(1<<i)).bit_count())
            if not t: break
            t=(t-1)&S
    return clean(p,D,("pack"+str(w),))

def split(t,i,j,b):
    p,D,n,d,h=t
    I,J=1<<i,1<<j
    K=1<<max(n,j+1)
    q={}
    roots=set()
    for s,c in p.items():
        a=s&(I|J)
        if a==0 or a==I|J:
            q[s]=2*c*(b if a else 1)
        else:
            roots.add(s^a)
    for r in roots:
        x,y=p.get(r|I,0),b*p.get(r|J,0)
        if x+y:
            q[r|I]=q[r|J]=x+y
        if x-y:
            q[r|K]=x-y
            q[r|I|J|K]=y-x
    return clean(q,2*D,h+(("split",i,j,b),))

def fold(t,i,j,b):
    p,D,n,d,h=t
    I,J=1<<i,1<<j
    q=Counter()
    for s,c in p.items():
        if s&J: q[s^I^J]+=b*c
        else: q[s]+=c
    return clean(q,D,h+(("fold",i,j,b),))

# Independent or overlapping parents; choose high-parent pivots, including
# a dummy pivot. After embedding both, multiply their difference by x_i*x_j.
def glue(t,u,pi,pj,overlap):
    p,D,n,d,h=t
    q,E,m,e,k=u
    common=0
    fbits=list(range(1,n+(pi==n)))
    data=[i for i in range(m) if i!=pj]
    rng.shuffle(fbits)
    rng.shuffle(data)
    nb = max(fbits+[0])+1
    gm={}
    if pj<m: gm[pj]=0
    for a in data:
        if overlap and fbits:
            gm[a]=fbits.pop()
        else:
            gm[a]=nb
            nb+=1
    fm={pi:0}
    fm.update({a:b for b,a in enumerate((a for a in range(n) if a!=pi),1)})
    twist=1|(1<<nb)
    V=math.lcm(D,E)
    ret=Counter()
    for dic,mapping,sgn,scale in [(p,fm,1,V//D),(q,gm,-1,V//E)]:
        for s,c in dic.items():
            r=sum(1<<b for a,b in mapping.items() if s>>a&1)
            ret[r]+=scale*c
            ret[r^twist]+=sgn*scale*c
    return clean(ret,2*V,(("glue",h,k,pi,pj,tuple(sorted(gm.items())),nb),))

def checkweights(t):
    global hit
    key=fp(t)
    if key in seenopt: return
    seenopt.add(key)
    p,D,n,d,h=t
    ids=[i for i in range(n) if p.get(1<<i,0)>0]
    if not ids: return
    mask=sum(1<<i for i in ids)
    masks=sorted({s&mask for s in p},key=int.bit_count,reverse=True)
    rows=[]
    for s in masks:
        if not any((s|r)==r for r in rows):
            rows.append(s)
    B=np.array([[(s>>i)&1 for i in ids] for s in rows],dtype=float)
    a=np.array([p[1<<i]/D for i in ids])
    # Cutting planes in the exact supported-monomial constraints.
    x=np.full(len(ids),1/math.sqrt(max(r.bit_count() for r in rows)))
    active=set(np.argsort(-(B@(x*x)))[:min(12,len(rows))])
    for _ in range(16):
        M=B[sorted(active),:]
        res=minimize(lambda v:-a@v,x,jac=lambda v:-a,bounds=[(0,1)]*len(ids),
           constraints=[dict(type="ineq",fun=lambda v:1-M@(v*v),jac=lambda v:-2*M*v)],
           method="SLSQP",options={"maxiter":60,"ftol":2e-10})
        x=res.x
        viol=B@(x*x)
        bad=np.flatnonzero(viol>1+1e-8)
        if not len(bad): break
        new=set(bad[np.argsort(-viol[bad])[:12]])-active
        if not new: break
        active.update(new)
    w=[0]*n
    for i,v in zip(ids,x): w[i]=max(0,round(float(v)*10**6))
    cost=max(sum(w[i]**2 for i in ids if s>>i&1) for s in rows)
    val=sum(p.get(1<<i,0)*w[i] for i in ids)
    ratio=val/(D*math.sqrt(cost)) if cost else 0
    if n>=8 and ratio>best.get("weighted",(0,))[0]:
        best["weighted"]=(ratio,n,d,mass(t),h,tuple(w))
    counts["optimized"]+=1
    if val*val>D*D*cost:
        hit=(t,w,val,cost)

base=[pack(5),pack(7)]
for n in (1,3,5,7,9):
    base.append(table([1 if 2*x.bit_count()<n else -1 for x in range(1<<n)],"maj"+str(n)))
for n,z in [(6,0x7ff8eca8eac8e001),(6,0x8007135715371ffe),(4,0x1be4),
            (5,0x7eeefac0)]:
    base.append(table([1-2*((z>>x)&1) for x in range(1<<n)],hex(z)))
seeds=list(base)
for _ in range(240):
    t=rng.choice([base[0]]*3+base)
    u=rng.choice([base[0]]*3+base)
    pi=rng.randrange(t[2]+1)
    pj=rng.randrange(u[2]+1)
    g=glue(t,u,pi,pj,rng.randrange(2))
    if g[3]<=11 and len(g[0])<=1300: seeds.append(g)
seeds=list({fp(t):t for t in seeds}.values())

def explore(cap,rounds):
    global hit
    pool=[t for t in seeds if t[3]<=cap]
    rng.shuffle(pool)
    beam=sorted(pool,key=lambda t:mass(t)/math.sqrt(cap)+rng.random()*.22,reverse=True)[:9]
    visited={fp(t) for t in beam}
    for _ in range(rounds):
        if time.monotonic()>stop or hit: return
        actions=[]
        for t in beam:
            p,D,n,d,h=t
            A=sum(p.get(1<<i,0) for i in range(n))
            top={s:c for s,c in p.items() if s.bit_count()==d}
            # For fixed i,j a degree-d term can cause overflow iff the top
            # tensor has a nonzero antisymmetric component on this pair.
            for i,j in itertools.combinations(range(n+1),2):
                I,J=1<<i,1<<j
                x,y=p.get(I,0),p.get(J,0)
                for b in (1,-1):
                    if j==n and b==-1: continue
                    if n<32 and len(p)<1200:
                        v=A-x-y+abs(x+b*y)+abs(x-b*y)/2
                        if x or y:
                            grow=any((s&(I|J)) in (I,J) and c!=b*top.get(s^I^J,0)
                                     for s,c in top.items())
                            if d+2*grow<=cap:
                                actions.append((v/D+rng.random()*.075,t,split,i,j,b))
                    if j<n:
                        v=abs(x+b*y)+sum(abs(p.get(1<<a,0)+b*p.get((1<<a)|I|J,0))
                                         for a in range(n) if a!=i and a!=j)
                        actions.append((v/D+rng.random()*.085,t,fold,i,j,b))
        actions.sort(key=lambda z:-z[0])
        nxt=[]
        coarse=Counter()
        for _,t,move,i,j,b in actions[:1300]:
            v=move(t,i,j,b)
            k=fp(v)
            if k in visited or coarse[k[:4]]>=2: continue
            visited.add(k)
            coarse[k[:4]]+=1
            n,d=v[2:4]
            L=mass(v)
            if L>best.get(cap,(0,))[0]:
                best[cap]=(L,n,d,v[-1])
            if L*L>d+1e-10:
                checkweights(v)
            nxt.append(v)
            if len(nxt)>=8: break
        if not nxt: return
        nxt.append(rng.choice(pool))
        for t in nxt[:4]:
            checkweights(t)
            if hit: return
        counts["beam rounds"]+=1
        beam=nxt

with threadpool_limits(limits=1):
    for t in seeds:
        checkweights(t)
        if hit: break
    while time.monotonic()<stop and not hit:
        for cap in [7,9,7,11,9,5]:
            explore(cap,12)
            if time.monotonic()>stop or hit: break
print("distinct seeds:",len(seeds),"counts:",dict(counts))
for k,v in best.items(): print(k,v)
if hit:
    t,w,val,cost=hit
    print("STRICT",t[1:],w,val,cost,"spectrum",sorted(t[0].items()))
```
