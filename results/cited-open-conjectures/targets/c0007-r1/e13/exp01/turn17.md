```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Complete the high-edge half of the two-bag experiment of turn 16.
# u,v are red-adjacent degree-six marks of a minimum K4, with 12 common
# red neighbours T. Each has five private blue neighbours and both see p
# blue. Search 89 and 90 together, now allowing H60 and H61 on either side.
start=monotonic()
V=tuple(range(25)); T=V[:12]
u,v,p=12,18,24
L,D=V[13:18],V[19:24]
S=V[12:]
pairs=list(combinations(V,2)); tid=list(combinations(T,2))
idx={q:i for i,q in enumerate(pairs)}
def eid(a,b):return idx[min(a,b),max(a,b)]
def bits(m):
    while m:
        z=m&-m;yield z.bit_length()-1;m^=z
def mask(it):return sum(1<<j for j in it)
def pc(m):return m.bit_count()
rep=(0x116b42fa659d2680,0x55295ebb415c780,0x55295ebbc11c780,
     0x55295ebbc15c780,0x214d296d7a16a740)
# Turn 10's exhaustively solved root-compatible (eH,k,J,t) classes.
bags=[]
for k in (0,1,2,3):
    off=int(k!=3)
    for e,J,t in [(58,1,(3,4,0,0,0)),(59,1,(3,4,0,0,1)),
                  (60,1,(3,4,0,0,2)),(60,1,(3,4,0,1,1)),
                  (60,3,(4,3,3,0,0))]:
        bags.append((e+off,k,J,t))
    if k==3:
        bags.extend((e,k,J,t) for e,J,t in (
            (59,1,(3,5,0,0,0)),(60,1,(3,5,0,0,1)),
            (61,1,(3,4,0,0,3)),(61,1,(3,4,0,1,2)),(61,1,(3,4,1,1,1)),
            (61,1,(3,5,0,0,2)),(61,1,(3,5,0,1,1)),
            (61,3,(4,3,3,0,1)),(61,3,(4,3,4,0,0))))
bags.sort()
assert Counter(e for e,*_ in bags)=={58:1,59:5,60:7,61:16}

P5=list(combinations(range(5),2))
sat=[(3,(1792,2074,0,0,0)),(0,(3088,645,0,0,0)),
     (1,(3328,27,0,0,0)),(1,(3328,538,0,0,0)),(2,(3328,538,0,0,0))]
sat += [(3,(1792,2074,0,0,z)) for z in (1,2,32,256,512,2048)]
sat += [(3,(1792,2075,0,0,0)),(3,(1792,2106,0,0,0))]
aut={};RT={}
for k,g in enumerate(rep[:4]):
    G=nx.Graph();G.add_nodes_from(T);G.add_edges_from(q for h,q in enumerate(tid) if g>>h&1)
    RT[k]=[mask(G[i]) for i in T]
    aut[k]=[tuple(f[i] for i in T) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
@lru_cache(None)
def im(m,o):return mask(o[i] for i in bits(m))
@lru_cache(None)
def pins(A):
    e,k,J,t=A
    if e<=59:
        return tuple(X for kk,X in sat if kk==k and tuple(map(pc,X))==t)
    # Quotient just the first red pair's T contacts by Aut(T). All
    # other contact sets will be free, including those of the second bag.
    R=RT[k];out=[]
    left={mask(q) for q in combinations(T,t[0])}
    while left:
        a=min(left);left.difference_update(im(a,o) for o in aut[k])
        stab=[o for o in aut[k] if im(a,o)==a]
        right={mask(q) for q in combinations(T,t[1])}
        while right:
            b=min(right);right.difference_update(im(b,o) for o in stab)
            z=4095^(a|b)
            if not any(z&R[i] for i in bits(z)):out.append((a,b))
    return tuple(out)

five=[mask(eid(a,b) for a,b in combinations(q,2)) for q in combinations(V,5)]
four=list(combinations(V,4))
badex=sorted(set(permutations((2,0,0,0)))|set(permutations((1,1,0,0))))
class CN:
    def __init__(self):
        self.n=301; self.cs=[[301]];self.mem={}
    def new(self):
        self.n+=1;return self.n
    def add(self,*l):
        if 301 not in l:self.cs.append([z for z in l if z!=-301])
    def AND(self,l):
        s=set(l)
        if -301 in s or any(-i in s for i in s):return -301
        s.discard(301)
        if not s:return 301
        if len(s)==1:return next(iter(s))
        key=tuple(sorted(s))
        if key not in self.mem:
            y=self.new();self.mem[key]=y
            for z in key:self.add(-y,z)
            self.add(y,*[-z for z in key])
        return self.mem[key]
    def bound(self,l,b,op):
        b-=l.count(301);l=[z for z in l if abs(z)!=301]
        if op!='le' and b>len(l) or op!='ge' and b<0:self.add();return
        if not l or op=='le' and b>=len(l) or op=='ge' and b<=0:return
        if b==0 or b==len(l):
            for z in l:self.add(z if b else -z)
            return
        c={'ge':CardEnc.atleast,'le':CardEnc.atmost,'eq':CardEnc.equals}[op](
            lits=l,bound=b,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,c.nv);self.cs.extend(c.clauses)
    def thresholds(self,l,up):
        vals=[z for z in l if abs(z)!=301]
        ds=[301]+[-301]*up
        for z in vals:
            ds=[301]+[-self.AND([-ds[j],-self.AND([ds[j-1],z])]) for j in range(1,up+1)]
        return ds

def base(A,B):
    ea,k,J,t=A;eb,_,K,w=B;R=RT[k];et=66-pc(rep[k])
    F=CN();E=[-301]*300
    def edge(a,b):return E[eid(a,b)]
    def fix(a,b,val):
        j=eid(a,b);E[j]=(j+1 if val is None else 301 if val else -301)
    for i,j in tid:fix(i,j,not R[i]>>j&1)
    opts=pins(A);assert opts
    for side,mark,G,sz in ((L,u,J,t),(D,v,K,w)):
        for i,j in P5:fix(side[i],side[j],not G>>P5.index((i,j))&1)
        for i,x in enumerate(side):
            fix(mark,x,1)
            for h in T:
                val=None if sz[i] else False
                if side==L and i<len(opts[0]):
                    poss={z[i]>>h&1 for z in opts}
                    if len(poss)==1:val=poss.pop()
                fix(h,x,val)
            F.bound([edge(h,x) for h in T],sz[i],'eq')
        fix(mark,p,1)
    F.add(*(F.AND([edge(h,L[i]) if m>>h&1 else -edge(h,L[i])
                    for i,m in enumerate(X) for h in T]) for X in opts))
    free=list((i,j) for i in L for j in D)+[(h,p) for h in T+L+D]
    for i,j in free:fix(i,j,None)
    rest=90-ea-eb+et-2
    fl=[edge(i,j) for i,j in free]
    F.bound(fl,rest,'le');F.bound(fl,rest-1,'ge')
    F.bound([edge(i,p) for i in T],42-et,'le')
    # Calculate degrees keeping each bag row's already fixed contact
    # count as a constant; only cross and p edges can increase it.
    ds=[];baseval=[]
    for i in V:
        if i in L or i in D:
            side,sz,G=(L,t,J) if i in L else (D,w,K)
            n=side.index(i);b=5-sum(n in P5[h] for h in bits(G))+sz[n]
            ls=[edge(i,j) for j in ((D if i in L else L)+(p,))]
        else:
            ls=[edge(i,j) for j in V if j!=i];b=ls.count(301)
        baseval.append(b)
        ds.append(F.thresholds(ls,max(0,9-b)))
    def ge(i,z):
        j=z-baseval[i]
        return 301 if j<=0 else ds[i][j]
    for i in V:
        F.add(ge(i,6))
        F.add(ge(i,7),*(F.AND([edge(i,j),-ge(j,7)]) for j in V if i!=j))
    # For one red K4 containing u,v require sum <=28. For every red
    # K4 require sum >=27. With minimum degree 6, only sums 24..26
    # need exclusion; bounding its four ordered excesses suffices.
    low=[]
    for i,j in tid:
        if R[i]>>j&1:
            # Degree 10 is possible with a complementary 6. Compute
            # the <=10 test without truncating the threshold arrays.
            for a in range(6,11):
                def le(h,d):
                    b=baseval[h]
                    if d<b:return -301
                    if d<9:return -ge(h,d+1)
                    ls=[edge(h,y) for y in V if h!=y and abs(edge(h,y))!=301]
                    return -F.thresholds(ls,d+1-b)[-1]
                low.append(F.AND([le(i,a),le(j,16-a)]))
    F.add(*low)
    for Q in four:
        es=[edge(i,j) for i,j in combinations(Q,2)]
        if 301 not in es:
            for delta in badex:F.add(*es,*(ge(i,7+d) for i,d in zip(Q,delta)))
    for i in S:
        F.add(*(F.AND([-edge(a,b),-edge(a,c),-edge(b,c)])
                for a,b,c in combinations((j for j in S if j!=i),3)))
    blue=mask(k for k,z in enumerate(E) if z==301)
    live=mask(k for k,z in enumerate(E) if abs(z)!=301)
    W=[set() for _ in E];hits=set()
    for q in five:
        b=q&blue
        if b&(b-1):continue
        z=q&live
        if b:W[b.bit_length()-1].add(z)
        else:
            hits.add(z)
            for j in bits(z):W[j].add(z^(1<<j))
    for z in hits:F.add(*(j+1 for j in bits(z)))
    for j,wit in enumerate(W):
        if E[j]==-301 or 0 in wit:continue
        tmp=set();ts=[]
        for z in sorted(wit,key=lambda x:(pc(x),x)):
            y=(z-1)&z
            while y and y not in tmp:y=(y-1)&z
            if y:continue
            tmp.add(z);ts.append(F.AND([-h-1 for h in bits(z)]))
        F.add(-E[j],*ts)
    return F,E

def ordering(F,E):
    O={}
    for i,j in pairs:
        z=F.new();O[i,j]=z;O[j,i]=-z
    for i,j,h in combinations(V,3):
        F.add(-O[i,j],-O[j,h],O[i,h]);F.add(O[i,j],O[j,h],-O[i,h])
    Dct={(i,j):F.AND([O[i,j],E[eid(i,j)]]) for i in V for j in V
         if i!=j and E[eid(i,j)]!=-301}
    prev=Dct
    for k in range(2,6):
        nxt={}
        for (i,j),w in Dct.items():
            dest=F.new() if k<5 else -301;nxt[i,j]=dest
            for h in V:
                if h==i or h==j:continue
                q=(h,j) if k%2==0 else (i,h)
                if q in prev:F.add(-prev[q],-w,-(O[h,i] if k%2==0 else O[j,h]),dest)
        prev=nxt
    return O
def solve(F,t):
    with Solver(name='g4',bootstrap_with=F.cs,with_proof=True) as S0:
        timer=Timer(t,S0.interrupt);timer.start()
        try:
            a=S0.solve_limited(expect_interrupt=True)
            return a,(S0.get_model() if a else S0.get_proof() if a is False else None)
        finally:timer.cancel();timer.join()
def replay(F,pr,sec):
    end=monotonic()+sec
    with Solver(name='m22',bootstrap_with=F.cs) as Z:
        n=0
        for line in (pr or [])+['0']:
            if line.startswith('d'):continue
            if monotonic()>end:return 'replay-timeout',n
            c=list(map(int,line.split()));assert c.pop()==0
            if Z.propagate(assumptions=[-x for x in c])[0]:return 'non-RUP',n
            n+=1
            if not c:return 'checked',n
            Z.add_clause(c)

pool=[];easy=Counter();total=Counter()
for i,A in enumerate(bags):
    ea,k,J,t=A
    for B in bags[i:]:
        eb,kk,K,w=B
        if k!=kk or max(ea,eb)<=59:continue
        rest=90-ea-eb+(66-pc(rep[k]))-2
        total[ea,eb]+=1
        # The free edge budget must cover p's four additional incidences
        # and every degree-five satellite's deficit. Each edge covers at
        # most two of those incidences, and at most one on either side.
        deficits=[sum(sz[j]==sum(j in P5[h] for h in bits(G)) for j in range(5))
                  for G,sz in ((J,t),(K,w))]
        if rest<max(4,*deficits,(4+sum(deficits)+1)//2):
            easy[ea,eb]+=1
        else:pool.append((A,B))
print("pairs before/after deficit filter",dict(total),dict(Counter((a[0],b[0]) for a,b in pool)),
      "arithmetic exclusions",dict(easy),flush=True)
pool.sort(key=lambda q:(len(pins(q[0])), -q[0][0]-q[1][0],q))
out=Counter();pending=[];steps=0
for n,(A,B) in enumerate(pool):
    rem=start+276-monotonic()
    if rem<2:break
    F,E=base(A,B)
    share=rem/(len(pool)-n)
    ans,res=solve(F,max(.18,min(2,share*.45)))
    ph='unordered'
    if ans is not False:
        O=ordering(F,E);ph='joint order'
        ans,res=solve(F,max(.15,min(10,(start+276-monotonic())/(len(pool)-n)-.4)))
    if ans is False:
        st,ct=replay(F,res,max(.25,min(3,share*.45)));steps+=ct
    elif ans is None:
        st='UNKNOWN'
    else:
        model=set(res)
        seq=sorted(V,key=lambda i:sum(O[j,i] in model for j in V if j!=i))
        def blue(a,b):return E[eid(a,b)] in model
        nr=sum(all(not blue(i,j) for i,j in combinations(Q,2)) for Q in combinations(seq,5))
        na=sum(all(blue(i,j) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
               for a,b,c,d,e,f in combinations(seq,6))
        m=mask(i for i,(a,b) in enumerate(combinations(seq,2)) if not blue(a,b))
        assert nr==na==0 and 300-pc(m) in (89,90)
        print("CERTIFIED 25-vertex red lex mask",hex(m),300-pc(m),nr,na,flush=True)
        st='SAT'
    out[A[0],B[0],ph,st]+=1
    if st not in ('checked','SAT'):pending.append((A,B,st))
    if (n+1)%25==0:print("processed",n+1,round(monotonic()-start,1),flush=True)
    if ans:break
print("joint totals",dict(sorted(out.items())),"RUP additions",steps,"unrun",len(pool)-sum(out.values()),
      "unresolved",pending,"seconds",round(monotonic()-start,1))
```
