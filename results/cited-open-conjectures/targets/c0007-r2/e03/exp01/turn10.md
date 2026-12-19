```python
from itertools import combinations as C
from collections import Counter, defaultdict
from hashlib import sha256
from random import Random
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
rng=Random(42210)
E12=list(C(range(12),2))
I={e:i+1 for i,e in enumerate(E12)}
steps=((0,5),(1,5),(1,4),(2,4),(2,3))
F=[[-I[e] for e in C(q,2)] for q in C(range(12),3)]
F += [[I[q[i],q[j]] for i,j in steps] for q in C(range(12),6)]
cat=[]
with Solver(name='g4',bootstrap_with=F) as s:
    while s.solve():
        pos=set(s.get_model())
        m=sum(1<<i for i in range(66) if i+1 in pos)
        cat.append(m)
        s.add_clause([-(i+1) if m>>i&1 else i+1 for i in range(66)])
cat.sort()
assert sha256(b''.join(m.to_bytes(9,'little') for m in cat)).hexdigest()=='be60421eec8f150935468ab35028216937105a3d56a97c9d44ffae62aa989c06'

# In the two-disjoint-core branch the leftover vertex p need NOT be a
# maximum-degree vertex. Its residual degrees 14,15,16 still permit 210 edges.
# For each side retain exactly the gaps where insertion of p is AP6-free.
U=(1<<4096)-1
contains=[sum(1<<S for S in range(4096) if S>>i&1) for i in range(12)]
sizes={a:sum(1<<S for S in range(4096) if S.bit_count()==a) for a in (7,8,9)}
need=defaultdict(list)
for q in C(range(12),5):
    for r in range(6):
        w=list(q); w.insert(r,12)
        allowed=cm=0
        for i,j in steps:
            a,b=sorted((w[i],w[j]))
            if b==12: allowed |= contains[a]
            else: cm |= 1<<(I[a,b]-1)
        need[cm].append((0 if r==0 else q[r-1]+1,12 if r==5 else q[r],allowed))
groups=defaultdict(list)
for m in cat:
    adj=[0]*12
    for z,(i,j) in enumerate(E12):
        if m>>z&1:
            adj[i]|=1<<j
            adj[j]|=1<<i
    ind=[0]*4096
    for S in range(1,4096):
        z=S&-S
        ind[S]=max(ind[S^z],1+ind[(S^z)&~adj[z.bit_length()-1]])
    good=[U]*13
    for cm,rr in need.items():
        if m&cm: continue
        for lo,hi,bits in rr:
            for g in range(lo,hi+1): good[g]&=bits
    anygood=0
    for bits in good: anygood|=bits
    for a,z in sizes.items():
        if a+m.bit_count()<36: continue
        z &= anygood
        while z:
            bit=z&-z; z-=bit
            S=bit.bit_length()-1
            tau=a-ind[S]
            if tau>4: continue
            gaps=sum(1<<g for g,v in enumerate(good) if bit&v)
            groups[a,m.bit_count(),tau].append((m,S,gaps))
cases=[]
for ka in sorted(groups):
    a,ea,ta=ka
    for kb in sorted(groups):
        if kb<ka: continue
        b,eb,tb=kb
        d0=a+b
        if d0>16: continue
        budget=ea+eb+d0+144-210
        if ta*tb<=budget:
            cases.append((ka,kb,budget))
print("profile pairs admitting a rectangular blue cross-edge cover:",
      [(ka,kb,u) for ka,kb,u in cases],flush=True)

E25=list(C(range(25),2))
T=10**8
stats=Counter()
best=10**6
def search(A,B,limit):
    global best
    ma,sa,ga=A; mb,sb,gb=B
    budget=ma.bit_count()+mb.bit_count()+sa.bit_count()+sb.bit_count()+144-210
    nv=0
    F=[]
    def fresh():
        nonlocal nv
        nv+=1
        return nv
    def add(*xs):
        if T not in xs:
            F.append([x for x in xs if x!=-T])
    less={}; blue={}
    def lt(i,j):
        return less[i,j] if i<j else -less[j,i]
    for i,j in E25:
        if j==24:
            blue[i,j]=-T if (sa if i<12 else sb)>>(i%12)&1 else T
            less[i,j]=fresh()
        elif i<12<=j:
            # A K5 must use p, two vertices of A, and two of B.
            # Cross blue edges outside S_A x S_B can therefore be made
            # red without creating a K5; this also cannot create a blue AP.
            blue[i,j]=fresh() if sa>>i&sb>>(j-12)&1 else -T
            less[i,j]=fresh()
        else:
            blue[i,j]=-T if (ma if i<12 else mb)>>(I[i%12,j%12]-1)&1 else T
            less[i,j]=T
    for i,j,k in C(range(25),3):
        add(-lt(i,j),-lt(j,k),lt(i,k))
        add(lt(i,j),lt(j,k),-lt(i,k))
    for base,gaps in ((0,ga),(12,gb)):
        for g in range(13):
            if gaps>>g&1: continue
            add(-lt(base+g-1,24) if g else -T,lt(base+g,24) if g<12 else -T)
    ea=[(u,v) for u,v in E12 if sa>>u&sa>>v&1 and blue[u,v]==-T]
    eb=[(12+u,12+v) for u,v in E12 if sb>>u&sb>>v&1 and blue[12+u,12+v]==-T]
    for i,j in ea:
        for u,v in eb:
            add(blue[i,u],blue[i,v],blue[j,u],blue[j,v])
    xs=[x for x in blue.values() if abs(x)!=T]
    cc=CardEnc.atmost(lits=xs,bound=budget,top_id=nv,encoding=EncType.seqcounter)
    F.extend(cc.clauses); nv=cc.nv
    # Red pair and red triangle caps at the leftover vertex. These cut
    # cross completions before any order is chosen.
    for side,S,O,opp,offset in ((0,sa,sb,mb,12),(12,sb,sa,ma,0)):
        for i in range(12):
            if not S>>i&1: continue
            intra=sum(S>>j&1 and blue[tuple(sorted((side+i,side+j)))]==-T
                      for j in range(12) if j!=i)
            cross=[blue[tuple(sorted((side+i,offset+j)))] for j in range(12) if O>>j&1]
            lower=intra+O.bit_count()-12
            if lower>0:
                cc=CardEnc.atleast(lits=cross,bound=lower,top_id=nv,encoding=EncType.seqcounter)
                F.extend(cc.clauses); nv=cc.nv
        for i,j in E12:
            if not(S>>i&S>>j&1) or blue[side+i,side+j]!=-T: continue
            hits=[]
            for h in range(12):
                if not O>>h&1: continue
                x=blue[tuple(sorted((side+i,offset+h)))]
                y=blue[tuple(sorted((side+j,offset+h)))]
                z=fresh(); hits.append(z); add(-z,x,y)
            cc=CardEnc.atleast(lits=hits,bound=O.bit_count()-5,top_id=nv,encoding=EncType.seqcounter)
            F.extend(cc.clauses); nv=cc.nv
    seen=set()
    with Solver(name='m22',bootstrap_with=F) as s:
        s.set_phases([-x for x in xs])
        for it in range(limit):
            s.conf_budget(3000)
            ans=s.solve_limited()
            if ans is not True:
                return ('timeout' if ans is None else 'solver-exhausted',it)
            pos={x for x in s.get_model() if x>0}
            def val(x):
                if abs(x)==T: return x>0
                return (abs(x) in pos)==(x>0)
            order=sorted(range(25),key=lambda u:sum(val(lt(v,u)) for v in range(25) if v!=u))
            assert all(val(lt(order[i],order[j])) for i,j in E25)
            adj=[0]*25
            mask=0
            for z,(i,j) in enumerate(E25):
                if val(blue[tuple(sorted((order[i],order[j])))]):
                    adj[i]|=1<<j; adj[j]|=1<<i
                else:
                    mask|=1<<z
            local=set()
            paths=0
            def verts(B):
                while B:
                    h=B&-B; B-=h
                    yield h.bit_length()-1
            for a in range(25):
                for f in verts(adj[a] & ~((1<<(a+1))-1)):
                    for b in verts(adj[f] & ((1<<f)-(1<<(a+1)))):
                        for e in verts(adj[b] & ((1<<f)-(1<<(b+1)))):
                            for c in verts(adj[e] & ((1<<e)-(1<<(b+1)))):
                                for d in verts(adj[c] & ((1<<e)-(1<<(c+1)))):
                                    paths+=1
                                    q=[order[t] for t in (a,b,c,d,e,f)]
                                    clause=[-lt(u,v) for u,v in zip(q,q[1:])]
                                    clause.extend(-blue[tuple(sorted((q[i],q[j])))] for i,j in steps)
                                    assert T not in clause
                                    local.add(tuple(sorted(set(x for x in clause if x!=-T))))
            if paths<best:
                best=paths
                print("best actual K5-free 25 mask",hex(mask),"blue AP6",paths,
                      "red edges",mask.bit_count(),"leftover degree",sa.bit_count()+sb.bit_count(),
                      flush=True)
            if not paths:
                red={e for z,e in enumerate(E25) if mask>>z&1}
                K=sum(all(e in red for e in C(q,2)) for q in C(range(25),5))
                P=sum(not any((q[i],q[j]) in red for i,j in steps) for q in C(range(25),6))
                deg=[sum(i in e for e in red) for i in range(25)]
                assert K==P==0 and max(deg) in (17,18)
                print("25 CERT",hex(mask),"checked",53130,K,177100,P,
                      "red degrees",deg,flush=True)
                return ('SAT',it+1)
            assert local.isdisjoint(seen)
            for cl in local: s.add_clause(cl)
            seen.update(local)
    return ('model-limit',limit)

attempted=set()
iterations=0
for turn in range(30000):
    if not cases or monotonic()-start>240: break
    ka,kb,budget=rng.choice(cases)
    A=rng.choice(groups[ka]); B=rng.choice(groups[kb])
    key=tuple(sorted((A,B)))
    if key in attempted: continue
    attempted.add(key)
    status,used=search(A,B,80)
    stats[status]+=1; iterations+=used
    if status=='SAT': break
print("distinct ordered signature pairs",len(attempted),"statuses",dict(stats),
      "full cross-edge/order models separated",iterations,"best AP count",best,
      "elapsed",round(monotonic()-start,1),flush=True)
```
