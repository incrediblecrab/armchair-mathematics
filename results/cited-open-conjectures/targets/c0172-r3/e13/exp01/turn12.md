```python
from itertools import product, permutations, combinations
from functools import lru_cache, reduce
from collections import Counter
from random import Random
from time import monotonic
from pysat.solvers import Solver

clock = monotonic()
def cap(a): return 15 if a.bit_count() >= 3 else a
S = [(u,r,a,b) for u,r,a,b in product(range(4),range(4),range(1,16),range(1,16))
     if a==cap(a) and b==cap(b) and a>>r&1 and b>>u&1]
ix = {s:i for i,s in enumerate(S)}
bit = [1<<i for i in range(len(S))]
cm = [sum(bit[i] for i,s in enumerate(S) if s[0]==c) for c in range(4)]
class T:
    def __init__(self,rows): self.rows=tuple(rows)
@lru_cache(maxsize=90000)
def im(t,m):
    z=0
    while m:
        p=m&-m; z|=t.rows[p.bit_length()-1]; m-=p
    return z
P=[]
for p in permutations(range(4)):
    pm=[sum(1<<p[c] for c in range(4) if a>>c&1) for a in range(16)]
    P.append(T(bit[ix[p[u],p[r],pm[a],pm[b]]] for u,r,a,b in S))
orb={}; used=set()
for i in range(len(S)):
    if i not in used:
        orb[i]={p.rows[i].bit_length()-1:p for p in P}
        used.update(orb[i])
def lift(f):
    rows=[0]*400
    for i,oo in orb.items():
        m=f(i)
        for j,p in oo.items(): rows[j]=im(p,m)
    return T(rows)
def mul(t,w): return lift(lambda i:im(w,t.rows[i]))
def move(i,c):
    u,r,a,b=S[i]
    if c: return sum(bit[ix[v,r,(1<<u)|(1<<r),cap(b|(1<<v))]]
                     for v in range(4) if cap(a|(1<<v))==15)
    return sum(bit[ix[u,v,cap(a|(1<<v)),(1<<u)|(1<<r)]]
               for v in range(4) if cap(b|(1<<v))==15)
C=lift(lambda i:move(i,1)); R=lift(lambda i:move(i,0)); I=T(bit)
W=T(sum(bit[j] for j,(v,s,c,e) in enumerate(S) if (u,r)==(v,s) and c&a==c and e&b==e)
    for u,r,a,b in S)
add=[T(bit[ix[u,r,cap(a|k),b]] for u,r,a,b in S) for k in range(16)]
@lru_cache(None)
def edge(k,lower):
    t=C if k==0 else mul(R,edge(k-1,False))
    return mul(t,W) if lower else t

def face(ts,hub,lower):
    if lower and not hub:
        return reduce(mul,ts)
    if lower and len(ts)>3:
        ts=ts[:2]+[reduce(mul,ts[2:])]
    def row(i):
        u=S[i][0]; ans=0
        for v in range(4):
            for h in (range(4) if hub else [-1]):
                hb=0 if h<0 else 1<<h
                dp={(1<<u) if hub else 15:add[(1<<v)|hb].rows[i]}
                for t in ts[:-1]:
                    nd={}
                    for seen,m in dp.items():
                        y=im(t,m)
                        for c,mask in enumerate(cm):
                            if y&mask:
                                k=cap(seen|(1<<c))
                                nd[k]=nd.get(k,0)|im(add[hb],y&mask)
                    dp=nd
                for seen,m in dp.items():
                    if cap(seen|(1<<v))==15:
                        ans|=im(add[(1<<u)|hb],im(ts[-1],m)&cm[v])
        return im(W,ans) if lower else ans
    return lift(row)

def generate(seed):
    rng=Random(seed)
    q=list(range(3+seed%5))
    cells=[(q,len(q)>3 or seed%2==0)]
    live=list(zip(q,q[1:]+q[:1]))
    fresh=len(q)
    for _ in range(2+seed%9):
        j=rng.randrange(len(live)); a,b=live[j]
        length=rng.choice([3,3,3,4,5,6,7])
        marked=length>3 or rng.randrange(2)==0
        side=[a]+list(range(fresh,fresh+length-2))+[b]
        fresh+=length-2
        cells.append((side,marked))
        live[j:j+1]=list(zip(side,side[1:]))
    vmap={a:i for i,(a,b) in enumerate(live)}
    cells=[(sorted(vmap[a] for a in q),marked) for q,marked in cells]
    ks=[0]*fresh
    for u in rng.sample(range(fresh),3): ks[u]=1
    if seed%4:
        for i in range(fresh):
            ks[i]+=rng.choice([0,0,0,0,1,2,4,8])
    return cells,ks

def instance(cells,ks):
    m=len(ks); L=sum(ks)
    polys={}; fs=[]; n=m
    for q,marked in cells:
        assert (q[0],q[-1]) not in polys
        polys[q[0],q[-1]]=q,marked
        if marked:
            fs.extend((n,a,b) for a,b in zip(q,q[1:]+q[:1]))
            n+=1
        else:
            assert len(q)==3
            fs.append(tuple(q))
    base=n
    r=lambda j:base+j%L
    j=0
    for u,k in enumerate(ks):
        for _ in range(k):
            fs.append((u,r(j),r(j+1))); j+=1
        fs.append(((u+1)%m,u,r(j)))
    n=base+L
    nb=[set() for _ in range(n)]
    darts=set()
    for a,b,c in fs:
        assert len({a,b,c})==3
        for v,w in ((a,b),(b,c),(c,a)):
            assert (v,w) not in darts
            darts.add((v,w)); nb[v].add(w); nb[w].add(v)
    assert {(v,w) for v,w in darts if (w,v) not in darts}=={(r(j),r(j+1)) for j in range(L)}
    assert n-sum(map(len,nb))//2+len(fs)==1
    def table(lower):
        def region(a,b):
            if b==a+1: return edge(ks[a],lower)
            q,marked=polys[a,b]
            return face([region(x,y) for x,y in zip(q,q[1:])],marked,lower)
        return mul(region(0,m-1),edge(ks[-1],lower))
    # At the root spoke, both supplies are known sets of ORIGINAL
    # neighbors. The last C reset core 0; the last R reset rim vertex r(0).
    last=max(i for i,k in enumerate(ks) if k)
    previous=({m-1,r(0)}, {r(-1),0,*range(last,m)})
    assert previous[0]<=nb[0] and previous[1]<=nb[r(0)]
    return table,nb,r(0),previous

def actual_diagonal(nb,r0,previous):
    n=len(nb); clauses=[]
    x=lambda v,c:1+4*v+c
    for v,neigh in enumerate(nb):
        clauses.append([x(v,c) for c in range(4)])
        clauses.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        for bad in combinations(range(4),min(len(neigh),3)-1):
            clauses.append([x(w,c) for w in neigh for c in range(4) if c not in bad])
    def flag(j,c): return 1+4*n+5*j+c
    for j,N in enumerate(previous):
        for c in range(4):
            clauses.append([-flag(j,c)]+[x(w,c) for w in N])
            clauses.extend([-x(w,c),flag(j,c)] for w in N)
        for a,b in combinations(range(4),2):
            clauses.append([-flag(j,4),flag(j,a),flag(j,b)])
    diag=0; models=0
    with Solver(name='g3',bootstrap_with=clauses) as so:
        for i,oo in orb.items():
            u,r,a,b=S[i]
            pin=[x(0,u),x(r0,r)]
            for j,mask in enumerate((a,b)):
                if mask==15: pin.append(flag(j,4))
                else: pin.extend(flag(j,c) if mask>>c&1 else -flag(j,c) for c in range(4))
            if so.solve(assumptions=pin):
                pos=set(x for x in so.get_model() if x>0)
                color=[next(c for c in range(4) if x(v,c) in pos) for v in range(n)]
                assert all(len({color[w] for w in N})>=min(3,len(N)) for N in nb)
                assert [cap(sum(1<<c for c in {color[w] for w in N})) for N in previous]==[a,b]
                models+=1
                diag|=sum(bit[j] for j in oo)
    return diag,models

stats=Counter(); ranges={}; tri_hubs=0
for seed in range(64):
    cells,ks=generate(seed)
    table,nb,r0,previous=instance(cells,ks)
    exact,lower=table(False),table(True)
    tr=lambda t:sum(bit[i] for i in range(400) if bit[i]&t.rows[i])
    d,models=actual_diagonal(nb,r0,previous)
    assert d==tr(exact), ("exact trace discrepancy",seed,cells,ks,(d^tr(exact)).bit_count())
    assert tr(lower) and not tr(lower)&~im(W,d), ("unsound lower trace",seed,cells,ks)
    stats['SAT state-orbit checks']+=len(orb)
    stats['SAT witnesses recomputed']+=models
    stats['exact diagonal memberships compared']+=400
    stats['lower diagonal memberships validated']+=tr(lower).bit_count()
    tri_hubs+=any(len(q)==3 and marked for q,marked in cells)
    for label,v in [('order',len(nb)),('hubs',sum(h for _,h in cells)),
                    ('rim',sum(ks)),('exact trace',d.bit_count()),('lower trace',tr(lower).bit_count())]:
        a,b=ranges.get(label,(v,v)); ranges[label]=min(a,v),max(b,v)
print("literal full-face diagonal vs original-neighborhood SAT, disks",64,
      "including triangular hub links",tri_hubs,dict(stats))
print("ranges",ranges,"seconds",round(monotonic()-clock,2))
```
