```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Glue two of the classified H58/H59 graphs along their entire T.
# This tests all minimum-anchor profiles in which two degree-six marks
# u,v see the same 12 common red neighbours and both red neighbourhoods
# have 58 or 59 blue edges. No order of either bag is prescribed.
start = monotonic()
T = tuple(range(12))
V = tuple(range(25))
u,v,p = 12,18,24
L,D = tuple(range(13,18)),tuple(range(19,24))
pair = list(combinations(V,2))
ti = list(combinations(T,2))
ix = {q:i for i,q in enumerate(pair)}
def eid(a,b): return ix[min(a,b),max(a,b)]
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z
def mask(it): return sum(1<<j for j in it)
def norm(X): return tuple(sorted(X[:2])+sorted(X[2:]))
rep=(0x116b42fa659d2680,0x55295ebb415c780,0x55295ebbc11c780,
     0x55295ebbc15c780,0x214d296d7a16a740)
hs=[(3,(1792,2074,0,0,0)),(0,(3088,645,0,0,0)),
    (1,(3328,27,0,0,0)),(1,(3328,538,0,0,0)),(2,(3328,538,0,0,0))]
hs += [(3,(1792,2074,0,0,j)) for j in (1,2,32,256,512,2048)]
hs += [(3,(1792,2075,0,0,0)),(3,(1792,2106,0,0,0))]
hs=[(k,norm(X)) for k,X in hs]
autos={}
reds={}
for k,g in enumerate(rep):
    G=nx.Graph()
    G.add_nodes_from(T)
    G.add_edges_from(q for h,q in enumerate(ti) if g>>h&1)
    reds[k]=tuple(G.edges)
    maps=[]
    for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        q=tuple(f[i] for i in T)
        maps.append(q)
    autos[k]=maps
@lru_cache(None)
def im(m,q):return mask(q[i] for i in bits(m))
def act(X,q):return norm(tuple(im(m,q) for m in X))

opt=list((a,b) for a in L for b in D)+[(a,p) for a in T+L+D]
optset=set(opt)
U=mask(eid(a,b) for a,b in opt)
optid={eid(a,b):1+j for j,(a,b) in enumerate(opt)}
five=[mask(eid(a,b) for a,b in combinations(q,2)) for q in combinations(V,5)]
def setup(k,A,B):
    fixed=set(q for h,q in enumerate(ti) if not rep[k]>>h&1)
    for bag,mark,X in [(L,u,A),(D,v,B)]:
        fixed.update(combinations((mark,)+bag,2))
        fixed.remove((bag[0],bag[1]))
        for w,m in zip(bag,X):
            fixed.update((i,w) for i in bits(m))
    fixed.update(((u,p),(v,p)))
    fixedbits=mask(eid(a,b) for a,b in fixed)
    deg=[sum(i in q for q in fixed) for i in V]
    assert deg[u]==deg[v]==6 and not fixedbits&U
    return fixedbits,deg

# For every red ij in T, {u,v,i,j} is already a red K4.
# The ONLY undecided edge incident with i in T is pi. Consequently
# its endpoint degree inequality is a unary or binary clause on p's
# contacts. Use every such inequality, not only the two marked roots.
stats=Counter()
pool=[]
for a,(k,A) in enumerate(hs):
    stab=[q for q in autos[k] if act(A,q)==A]
    for b in range(a,len(hs)):
        kk,X=hs[b]
        if k!=kk:continue
        unseen={act(X,q) for q in autos[k]}
        while unseen:
            B=min(unseen)
            unseen.difference_update(act(B,q) for q in stab)
            fixed,deg=setup(k,A,B)
            budgets=(58+(a!=0),58+(b!=0))
            stats[budgets,'overlays']+=1
            if min(deg[i] for i in T)<5 or any(deg[i]+deg[j]<13 for i,j in reds[k]):
                continue
            req=mask(i for i in T if deg[i]<6)
            clauses=[]
            for i,j in reds[k]:
                d=15-deg[i]-deg[j]
                if d==2:req |= 1<<i|1<<j
                if d==1:clauses.append(1<<i|1<<j)
            # If u,v are in a minimum K4, a red pair i,j must have
            # final degree sum 15 or 16. Also e(T+p)<=42.
            cap=42-(66-rep[k].bit_count())
            good=[]
            for z in range(4096):
                if z&req!=req or z.bit_count()>cap or any(not z&c for c in clauses):continue
                if min(deg[i]+deg[j]+(z>>i&1)+(z>>j&1) for i,j in reds[k])>16:continue
                good.append(z)
            if good:
                stats[budgets,'p-to-T projection']+=1
                stats[budgets,'labelled contact masks']+=len(good)
                pool.append((a,b,B,fixed,deg,good))
print("rooted overlays modulo simultaneous T automorphisms (bag roles retained):",
      dict(sorted(stats.items())), "to solve",len(pool),"seconds",round(monotonic()-start,1),flush=True)

ONE=301
class CN:
    def __init__(self):
        self.n=ONE;self.cs=[[ONE]];self.mem={}
    def new(self):
        self.n+=1;return self.n
    def add(self,*l):
        if ONE not in l:self.cs.append([x for x in l if x!=-ONE])
    def AND(self,l):
        s=set(l)
        if -ONE in s or any(-x in s for x in s):return -ONE
        s.discard(ONE)
        if not s:return ONE
        if len(s)==1:return next(iter(s))
        key=tuple(sorted(s))
        if key not in self.mem:
            z=self.new();self.mem[key]=z
            for y in key:self.add(-z,y)
            self.add(z,*[-y for y in key])
        return self.mem[key]
    def bound(self,l,b,ge):
        if ge and b<=0 or not ge and b>=len(l):return
        if ge and b>len(l) or not ge and b<0:self.add();return
        cn=(CardEnc.atleast if ge else CardEnc.atmost)(lits=l,bound=b,top_id=self.n,
                                                       encoding=EncType.seqcounter)
        self.cs.extend(cn.clauses);self.n=max(self.n,cn.nv)

def base(item):
    a,b,B,fixed,deg,good=item
    F=CN()
    E=[optid.get(i,ONE if fixed>>i&1 else -ONE) for i in range(300)]
    def e(i,j):return E[eid(i,j)]
    vs=list(optid.values())
    F.bound(vs,90-fixed.bit_count(),False)
    F.bound(vs,89-fixed.bit_count(),True)
    for j in V:
        F.bound([e(i,j) for i in V if i!=j and abs(e(i,j))!=ONE],6-deg[j],True)
    F.add(*(F.AND([e(i,p) if z>>i&1 else -e(i,p) for i in T]) for z in good))
    # Lex-sort the crossing rows of equal satellites only in the order-free
    # phase by instead imposing no symmetry conditions at all. The global
    # order can then distinguish all satellites in every possible way.
    hit=set()
    wit=[set() for _ in E]
    for q in five:
        on=q&fixed
        if on&(on-1):continue
        z=q&U
        if on:wit[on.bit_length()-1].add(z)
        else:
            hit.add(z)
            for i in bits(z):wit[i].add(z^(1<<i))
    for z in hit:F.add(*(optid[i] for i in bits(z)))
    for i,W in enumerate(wit):
        if E[i]==-ONE or 0 in W:continue
        terms=[];small=set()
        for z in sorted(W,key=lambda z:(z.bit_count(),z)):
            h=(z-1)&z
            while h and h not in small:h=(h-1)&z
            if h:continue
            small.add(z)
            terms.append(F.AND([-optid[i] for i in bits(z)]))
        F.add(-E[i],*terms)
    # Disjoint T's are impossible in the s>=27 joint minimal search.
    for j in V[12:]:
        F.add(*(F.AND([-e(c,d),-e(c,f),-e(d,f)])
                for c,d,f in combinations((i for i in V[12:] if i!=j),3)))
    return F,E

def ordering(F,E):
    O={}
    for i,j in pair:
        z=F.new();O[i,j]=z;O[j,i]=-z
    for i,j,h in combinations(V,3):
        F.add(-O[i,j],-O[j,h],O[i,h]);F.add(O[i,j],O[j,h],-O[i,h])
    D={(i,j):F.AND([O[i,j],E[eid(i,j)]]) for i in V for j in V
       if i!=j and E[eid(i,j)]!=-ONE}
    prev=D
    for k in range(2,6):
        nxt={}
        for (i,j),w in D.items():
            dest=F.new() if k<5 else -ONE
            nxt[i,j]=dest
            for h in V:
                if h==i or h==j:continue
                key=(h,j) if k%2==0 else (i,h)
                if key in prev:F.add(-prev[key],-w,-(O[h,i] if k%2==0 else O[j,h]),dest)
        prev=nxt
    return O

def solve(F,t):
    with Solver(name='g4',bootstrap_with=F.cs,with_proof=True) as S:
        alarm=Timer(t,S.interrupt);alarm.start()
        try:
            ans=S.solve_limited(expect_interrupt=True)
            return ans,(S.get_model() if ans else S.get_proof() if ans is False else None)
        finally:
            alarm.cancel();alarm.join()

def check(F,pr,sec):
    end=monotonic()+sec
    with Solver(name='m22',bootstrap_with=F.cs) as S:
        n=0
        for line in (pr or [])+['0']:
            if line.startswith('d'):continue
            if monotonic()>end:return 'replay-timeout',n
            c=list(map(int,line.split()))
            assert c.pop()==0
            if S.propagate(assumptions=[-x for x in c])[0]:return 'non-RUP',n
            n+=1
            if not c:return 'checked',n
            S.add_clause(c)

pool.sort(key=lambda t:(t[0]!=0,len(t[-1]),t[0],t[1],t[2]))
out=Counter(); steps=0; unknown=[]
for n,item in enumerate(pool):
    a,b,B,fix,deg,good=item
    rem=start+274-monotonic()
    if rem<2:break
    F,E=base(item)
    phase='unordered'
    ans,res=solve(F,max(.15,min(2,rem/(len(pool)-n)/3)))
    if ans is not False:
        phase='shared order';O=ordering(F,E)
        ans,res=solve(F,max(.15,min(18,(start+274-monotonic())/(len(pool)-n)-.3)))
    if ans is False:
        status,ct=check(F,res,min(3,max(.25,rem/(len(pool)-n)/3)))
        steps+=ct
    elif ans is None:
        status='UNKNOWN'
    else:
        model=set(res)
        order=sorted(V,key=lambda i:sum(O[j,i] in model for j in V if j!=i))
        def blue(i,j):return E[eid(i,j)] in model
        nr=sum(all(not blue(i,j) for i,j in combinations(q,2)) for q in combinations(order,5))
        na=sum(all(blue(i,j) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
               for a,b,c,d,e,f in combinations(order,6))
        m=mask(i for i,(a,b) in enumerate(combinations(order,2)) if not blue(a,b))
        assert nr==na==0 and 300-m.bit_count() in (89,90)
        print("CERTIFIED 25-vertex red lex mask",hex(m),"blue edges",300-m.bit_count(),
              "red K5",nr,"blue AP6",na,flush=True)
        status='SAT'
    out[58+(a!=0),58+(b!=0),phase,status]+=1
    if status not in ('checked','SAT'):unknown.append((a,b,B,status))
    if (n+1)%100==0:print("processed",n+1,"seconds",round(monotonic()-start,1),flush=True)
    if ans:break
print("joint totals",dict(out),"unrun",len(pool)-sum(out.values()),"RUP additions",steps,
      "unresolved sample",unknown[:8],"seconds",round(monotonic()-start,1))
```
