```python
from itertools import combinations as C
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from random import Random
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Restricted maximum-degree branch: after deleting the pivot, the remaining
# vertices partition into two ordered triangle-free 12-cores. Cross edges
# are NOT assumed red. First test all kernel/pivot signatures independently
# of the shuffle. Only then try actual shuffles on surviving signatures.
start=monotonic()
rng=Random(42207)
V=range(12)
es=list(C(V,2))
idx={e:i for i,e in enumerate(es)}
F=[[-1-idx[e] for e in C(q,2)] for q in C(V,3)]
F += [[1+idx[e] for e in ((a,f),(b,f),(b,e),(c,e),(c,d))]
      for a,b,c,d,e,f in C(V,6)]
cat=[]
with Solver(name='g4',bootstrap_with=F) as s:
    while s.solve():
        pos=set(s.get_model())
        m=sum(1<<i for i in range(66) if i+1 in pos)
        cat.append(m)
        s.add_clause([-(i+1) if m>>i&1 else i+1 for i in range(66)])
cat.sort()
assert sha256(b''.join(m.to_bytes(9,'little') for m in cat)).hexdigest()=='be60421eec8f150935468ab35028216937105a3d56a97c9d44ffae62aa989c06'

# Bit R in a 4096-bit integer represents the pivot red-neighbour mask R.
N=1<<12
allR=(1<<N)-1
contains=[sum(1<<r for r in range(N) if r>>i&1) for i in V]
need=defaultdict(list)
for q in C(V,5):
    for rank in range(6):
        w=list(q); w.insert(rank,-1)
        walk=[w[i] for i in (0,5,1,4,2,3)]
        coremask=0; allowed=0
        for a,b in zip(walk,walk[1:]):
            if min(a,b)==-1:
                allowed |= contains[max(a,b)]
            else:
                coremask |= 1<<idx[tuple(sorted((a,b)))]
        g0=0 if rank==0 else q[rank-1]+1
        g1=12 if rank==5 else q[rank]
        need[coremask].append((g0,g1,allowed))
sizes={a:sum(1<<r for r in range(N) if r.bit_count()==a) for a in range(7,12)}
def fraction_matching2(adj,S):
    # The bipartite double cover gives twice the fractional matching number.
    match=[-1]*12
    def augment(i,seen):
        opts=adj[i]&S
        while opts:
            z=opts&-opts; opts-=z
            j=z.bit_length()-1
            if seen[j]: continue
            seen[j]=1
            if match[j]<0 or augment(match[j],seen):
                match[j]=i
                return True
        return False
    return sum(augment(i,[0]*12) for i in V if S>>i&1)
groups=defaultdict(list)
for m in cat:
    adj=[0]*12
    for z,(i,j) in enumerate(es):
        if m>>z&1:
            adj[i]|=1<<j; adj[j]|=1<<i
    indep=[0]*N
    for S in range(1,N):
        b=S&-S
        indep[S]=max(indep[S^b],1+indep[(S^b)&~adj[b.bit_length()-1]])
    good=[allR]*13
    for cm,rs in need.items():
        if m&cm: continue
        for l,h,allowed in rs:
            for g in range(l,h+1):
                good[g]&=allowed
    for a,Sbits in sizes.items():
        if m.bit_count()+a<36: continue
        Z=0
        for gg in good: Z |= gg&Sbits
        while Z:
            b=Z&-Z; Z-=b
            S=b.bit_length()-1
            gaps=sum(1<<g for g,gg in enumerate(good) if gg&b)
            tau=a-indep[S]
            fm=fraction_matching2(adj,S)
            h5=sum(1 for i in V if S>>i&1 and adj[i].bit_count()==5)
            key=(m.bit_count(),a,tau,fm,h5)
            groups[key].append((m,S,gaps))
print("one-side ordered (kernel, pivot red set) signatures",
      sum(map(len,groups.values())),"profile classes",len(groups),
      "by pivot red degree",sorted(Counter({a:sum(len(v) for k,v in groups.items() if k[1]==a)
                                           for a in sizes}).items()),flush=True)
cases=defaultdict(list)
counts=Counter()
for ka in sorted(groups):
    ea,a,ta,fa,ha=ka
    for kb in sorted(groups):
        if kb<ka: continue
        eb,b,tb,fb,hb=kb
        d=a+b
        if d not in (17,18): continue
        budget=ea+eb+d+144-210
        # For each red edge uv in A's pivot neighbours, its blue cross
        # edges on u and v must hit EVERY red edge of B's pivot neighbours.
        # Thus their combined blue degree is at least tau(B'). Summing
        # with fractional matching weights gives the first lower bound.
        lb=max((fa*tb+1)//2,(fb*ta+1)//2,ha if d==17 else 0,hb if d==17 else 0)
        mult=len(groups[ka])*len(groups[kb])
        counts[d,"all"]+=mult
        if lb<=budget:
            cases[d].append((budget-lb,ka,kb))
            counts[d,"pass"]+=mult
print("unordered side-pair convention ka<=kb (ordered choices within equal profiles):",
      sorted(counts.items()),flush=True)
for d in (17,18):
    print("d",d,"surviving profile pairs by cross budget slack",
          sorted(Counter(slack for slack,ka,kb in cases[d]).items()),flush=True)

def trial(recA,recB,d,mode):
    ma,sa,ga=recA; mb,sb,gb=recB
    g=rng.choice([i for i in range(13) if ga>>i&1])
    h=rng.choice([i for i in range(13) if gb>>i&1])
    def merge(A,B):
        if mode==0: return A+B
        if mode==1: return B+A
        if mode==2:
            return [x for i in range(max(len(A),len(B))) for seq in (A,B) for x in seq[i:i+1]]
        flags=[0]*len(A)+[1]*len(B); rng.shuffle(flags)
        it=[iter(A),iter(B)]
        return [next(it[j]) for j in flags]
    order=merge(list(range(g)),list(range(12,12+h)))+[24]+merge(list(range(g,12)),list(range(12+h,24)))
    T=10**8
    G=[]; top=144
    def add(*xs):
        if T not in xs: G.append([x for x in xs if x!=-T])
    def blue(i,j):
        i,j=sorted((i,j))
        if j==24:
            return -T if ((sa if i<12 else sb)>>(i%12))&1 else T
        if i<12<=j: return 1+12*i+j-12
        return -T if (ma if i<12 else mb)>>idx[i%12,j%12]&1 else T
    def bound(xs,b,lower=False):
        nonlocal top
        b-=xs.count(T)
        ys=[x for x in xs if abs(x)!=T]
        if lower: ys,b=[-x for x in ys],len(ys)-b
        if b<0: G.append([])
        elif b==0: G.extend([[-x] for x in ys])
        elif b<len(ys):
            cc=CardEnc.atmost(lits=ys,bound=b,top_id=top,encoding=EncType.seqcounter)
            top=cc.nv; G.extend(cc.clauses)
    ea=[(u,v) for u,v in es if sa>>u&sa>>v&1 and blue(u,v)==-T]
    eb=[(12+u,12+v) for u,v in es if sb>>u&sb>>v&1 and blue(12+u,12+v)==-T]
    for u,v in ea:
        for i,j in eb: add(blue(u,i),blue(v,i),blue(u,j),blue(v,j))
    bound(list(range(1,145)),ma.bit_count()+mb.bit_count()+d+144-210)
    for i in range(24):
        bound([blue(i,j) for j in range(25) if i!=j],24-d,True)
    # Red triangles consisting of the pivot and an internal red edge
    # have at most five common red neighbours (all in the opposite side).
    for edges,others in ((ea,[12+i for i in V if sb>>i&1]),(eb,[i for i in V if sa>>i&1])):
        for u,v in edges:
            zs=[]
            for j in others:
                top+=1; zs.append(top)
                add(blue(u,j),blue(v,j),top)
            bound(zs,5)
    cache={}
    def AND(x,y):
        nonlocal top
        if -T in (x,y) or x==-y: return -T
        if x==T or x==y: return y
        if y==T: return x
        key=tuple(sorted((x,y)))
        if key not in cache:
            top+=1; cache[key]=top
            add(-x,-y,top); add(x,-top); add(y,-top)
        return cache[key]
    E={(i,j):blue(order[i],order[j]) for i,j in C(range(25),2)}
    reach=E
    for r in range(4):
        nr={}
        for i in range(25):
            acc=-T
            for j in (range(i) if r%2==0 else range(24,i,-1)):
                e=tuple(sorted((i,j)))
                nr[e]=AND(E[e],acc)
                acc=-AND(-acc,-reach[e])
        reach=nr
    for x in reach.values(): add(-x)
    with Solver(name='m22',bootstrap_with=G) as s:
        s.conf_budget(3000)
        ans=s.solve_limited()
        if ans is True:
            pos={x for x in s.get_model() if x>0}|{T}
            red={q for q in C(range(25),2) if E[q] not in pos}
            K=sum(all(e in red for e in C(q,2)) for q in C(range(25),5))
            P=sum(not any(e in red for e in ((a,f),(b,f),(b,e),(c,e),(c,v)))
                  for a,b,c,v,e,f in C(range(25),6))
            deg=[sum(i in e for e in red) for i in range(25)]
            assert K==P==0 and max(deg)==d
            print("25 CERT",hex(sum(1<<i for i,e in enumerate(C(range(25),2)) if e in red)),
                  len(red),K,P,deg,flush=True)
        return ans
stats=Counter()
active=[d for d in (17,18) if cases[d]]
for t in range(30000):
    if not active or monotonic()-start>235: break
    d=rng.choice(active)
    slack,ka,kb=rng.choice(cases[d])
    A=rng.choice(groups[ka]); B=rng.choice(groups[kb])
    ans=trial(A,B,d,t%4)
    stats[d,str(ans)]+=1
    if ans is True: break
print("fixed-shuffle searches (not a general UNSAT certificate)",sorted(stats.items()),
      "elapsed",round(monotonic()-start,1),flush=True)
```
