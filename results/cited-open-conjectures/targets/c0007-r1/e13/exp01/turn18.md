```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Complementary case to turns 16-17: the two red-adjacent degree-six
# marks have DISJOINT blue neighbourhoods. Their common red block T has
# 11 vertices. Exhaust the lowest edge layer e(T)=29 first.
start=monotonic()
T=tuple(range(11)); L=tuple(range(11,17)); D=tuple(range(17,23))
u,v=23,24
V=tuple(range(25))
pairs=list(combinations(V,2)); idx={q:i for i,q in enumerate(pairs)}
def eid(a,b): return idx[min(a,b),max(a,b)]
def bits(m):
    while m:
        z=m&-m; yield z.bit_length()-1; m^=z
def mask(it): return sum(1<<j for j in it)
def c2(n): return n*(n-1)//2

sub=[1]*2048
for m in range(1,2048):
    z=m&-m; sub[m]=sub[m^z]|(sub[m^z]<<z)
ok=[]
for n in T:
    M=(1<<n)-1; row=[(1<<(M+1))-1]
    for j in range(n):
        good=sum(1<<r for r in range(M+1) if not ((M^r)&((M^r)-1)&(1<<j)))
        row += [z&good for z in row]
    ok.append(row)
cat=[]
def grow(n,ind,right,four,g):
    if n==11:
        if c2(n)-g.bit_count()==29:cat.append(g)
        return
    M=(1<<n)-1; opts=ind&ok[n][four]
    while opts:
        q=opts&-opts; opts^=q
        r=q.bit_length()-1; b=M^r; h=b&right
        grow(n+1,ind|((ind&sub[b])<<(1<<n)),right|b,
             four|(b&((1<<max(0,h.bit_length()-1))-1)),g|(r<<c2(n)))
grow(0,1,0,0,0)
types=[]; buckets=defaultdict(list); multiplicity=Counter()
for g in cat:
    G=nx.Graph(); G.add_nodes_from(T)
    G.add_edges_from((a,b) for a,b in combinations(T,2) if g>>(c2(b)+a)&1)
    key=tuple(sorted((G.degree(i),tuple(sorted(G.degree(j) for j in G[i]))) for i in T))
    for k in buckets[key]:
        if nx.is_isomorphic(G,types[k]):break
    else:
        k=len(types);types.append(G);buckets[key].append(k)
    multiplicity[k]+=1
print("e(T)=29 complete ordered catalogue",len(cat),"unrooted types",len(types),
      "ordered multiplicities",dict(multiplicity),flush=True)

# The 12 anchor edges are already included in the two bags. With
# A=T+u+L, B=T+v+D one has e=e(A)+e(B)-29+|cut|. Both bags are
# red neighbourhoods of degree-six vertices, hence have >=58 edges.
# Thus |cut|<=3. Generate every 6x6 cut up to row/column permutations
# and transposition (the two degree-six marks are interchangeable).
def canoncut(Q):
    if not Q:return ()
    def orient(Q):
        rows=sorted({a for a,b in Q}); cols=sorted({b for a,b in Q})
        return min(tuple(sorted((r[a],s[b]) for a,b in Q))
                   for rr in permutations(range(len(rows))) for r in [dict(zip(rows,rr))]
                   for cc in permutations(range(len(cols))) for s in [dict(zip(cols,cc))])
    return min(orient(Q),orient(tuple((b,a) for a,b in Q)))
grid=[(a,b) for a in range(6) for b in range(6)]
cuts=sorted({canoncut(Q) for n in range(4) for Q in combinations(grid,n)},key=lambda q:(len(q),q))
print("canonical cuts through three edges",cuts,flush=True)

pp=list(combinations(range(6),2))
P6=list(permutations(range(6)))
pm=[tuple(pp.index(tuple(sorted((p[i],p[j])))) for i,j in pp) for p in P6]
# Independent necessary conditions for each bag, including the budgets
# of its possible partner. For a red pair in L its T contacts must
# cover all red edges in T; for a red triple they must cover all T.
Js=[]
seen=set()
for j in range(1,1<<15):
    if j in seen:continue
    ep=tuple(bits(j)); E={pp[h] for h in ep}
    orbit={mask(p[h] for h in ep) for p in pm}; seen.update(orbit)
    if any(all(z in E for z in combinations(q,2)) for q in combinations(range(6),4)):continue
    if any(all(z not in E for z in combinations(q,2)) for q in combinations(range(6),5)):continue
    ds=[sum(i in z for z in E) for i in range(6)]
    tri=[q for q in combinations(range(6),3) if all(z in E for z in combinations(q,2))]
    Js.append((j,ds,E,tri,orbit))

@lru_cache(None)
def validJ(tau,maxe):
    passing=set()
    for j,deg,es,tri,orb in Js:
        limit=maxe-29-21+j.bit_count()
        lower=[max(0,d-1) for d in deg]
        def possible(t,left):
            i=len(t)
            if i==6:return True
            for z in range(lower[i],min(9,left-sum(lower[i+1:]))+1):
                tt=t+(z,)
                if all(b!=i or tt[a]+tt[b]>=tau for a,b in es) and all(
                    c!=i or tt[a]+tt[b]+tt[c]>=11 for a,b,c in tri):
                    if possible(tt,left-z):return True
            return False
        if possible((),limit):passing.update(orb)
    return passing

@lru_cache(None)
def canonicalJ(tau,maxe,classes):
    valid=validJ(tau,maxe)
    ps=[h for h,p in enumerate(P6) if all(classes[i]==classes[p[i]] for i in range(6))]
    used=set(); out=[]
    for J in sorted(valid):
        if J in used:continue
        ep=tuple(bits(J));out.append(J)
        used.update(mask(pm[h][z] for z in ep) for h in ps)
    return out

ONE=301
class CN:
    def __init__(self):self.n=ONE;self.cs=[[ONE]];self.mem={}
    def new(self):
        self.n+=1;return self.n
    def add(self,*l):
        if ONE not in l:self.cs.append([z for z in l if z!=-ONE])
    def AND(self,l):
        s=set(l)
        if -ONE in s or any(-i in s for i in s):return -ONE
        s.discard(ONE)
        if not s:return ONE
        if len(s)==1:return next(iter(s))
        key=tuple(sorted(s))
        if key not in self.mem:
            y=self.new();self.mem[key]=y
            for z in key:self.add(-y,z)
            self.add(y,*[-z for z in key])
        return self.mem[key]
    def bound(self,l,b,ge):
        b-=l.count(ONE);l=[z for z in l if abs(z)!=ONE]
        if ge and b<=0 or not ge and b>=len(l):return
        if ge and b>len(l) or not ge and b<0:self.add();return
        cn=(CardEnc.atleast if ge else CardEnc.atmost)(lits=l,bound=b,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,cn.nv);self.cs.extend(cn.clauses)
    def thresh(self,l,up):
        ds=[ONE]+[-ONE]*up
        for z in l:
            ds=[ONE]+[-self.AND([-ds[j],-self.AND([ds[j-1],z])]) for j in range(1,up+1)]
        return ds

five=[mask(eid(a,b) for a,b in combinations(q,2)) for q in combinations(V,5)]
four=list(combinations(V,4))
dx=sorted(set(permutations((2,0,0,0)))|set(permutations((1,1,0,0))))
def pigeon(k,Q):
    # For each t, red K5 avoidance forces its contact column to hit
    # every red K4 of the fourteen vertices outside T. The test itself
    # is also present in the unreduced five-set clauses.
    G=types[k]
    tau=11-nx.algorithms.clique.graph_clique_number(nx.complement(G)) if hasattr(
        nx.algorithms.clique,'graph_clique_number') else 11-max(map(len,nx.find_cliques(nx.complement(G))))
    F=CN();E=[-ONE]*300
    def fix(a,b,w):
        j=eid(a,b);E[j]=j+1 if w is None else ONE if w else -ONE
    def e(a,b):return E[eid(a,b)]
    for a,b in combinations(T,2):fix(a,b,not G.has_edge(a,b))
    for bag,mark in ((L,u),(D,v)):
        for a,b in combinations(bag,2):fix(a,b,None)
        for a in bag:
            fix(mark,a,True)
            for h in T:fix(h,a,None)
    for i,j in Q:fix(L[i],D[j],True)
    hmax=61-len(Q)
    for bag,mark,cut in ((L,u,Q),(D,v,tuple((j,i) for i,j in Q))):
        classes=tuple(mask(j for a,j in cut if a==i) for i in range(6))
        options=canonicalJ(tau,hmax,classes)
        F.add(*(F.AND([-e(bag[a],bag[b]) if J>>h&1 else e(bag[a],bag[b])
                        for h,(a,b) in enumerate(pp)]) for J in options))
        local=[e(a,b) for a,b in combinations(T+bag+(mark,),2)]
        F.bound(local,58,True);F.bound(local,hmax,False)
    F.bound(E,89,True);F.bound(E,90,False)
    base=[];ds=[]
    for j in V:
        l=[e(j,i) for i in V if i!=j];b=l.count(ONE);base.append(b)
        ds.append(F.thresh([z for z in l if abs(z)!=ONE],max(0,11-b)))
    def ge(i,z):
        j=z-base[i]
        return ONE if j<=0 else ds[i][j]
    for i in V:
        F.add(ge(i,6))
        F.add(ge(i,7),*(F.AND([e(i,j),-ge(j,7)]) for j in V if i!=j))
    for q in four:
        es=[e(a,b) for a,b in combinations(q,2)]
        if ONE not in es:
            for d in dx:F.add(*es,*(ge(a,7+n) for a,n in zip(q,d)))
    F.add(*(F.AND([-ge(i,a+1),-ge(j,17-a)]) for i,j in G.edges for a in range(6,11)))
    # Any triangle in L (resp. D) together with any red edge in the
    # other bag must meet the chosen blue cut.
    B=mask(k for k,z in enumerate(E) if z==ONE);U=mask(k for k,z in enumerate(E) if abs(z)!=ONE)
    hit=set();W=[set() for _ in E]
    for q in five:
        b=q&B
        if b&(b-1):continue
        z=q&U
        if b:W[b.bit_length()-1].add(z)
        else:
            hit.add(z)
            for j in bits(z):W[j].add(z^(1<<j))
    for z in hit:F.add(*(h+1 for h in bits(z)))
    for j,wit in enumerate(W):
        if E[j]==-ONE or 0 in wit:continue
        used=set();terms=[]
        for z in sorted(wit,key=lambda m:(m.bit_count(),m)):
            y=(z-1)&z
            while y and y not in used:y=(y-1)&z
            if y:continue
            used.add(z);terms.append(F.AND([-h-1 for h in bits(z)]))
        F.add(-E[j],*terms)
    # Minimum K4 including u,v: when i,j complete it, replacement by
    # any satellite in its singleton class cannot lower its degree sum.
    # This additional fact is unnecessary for the following relaxation.
    return F,E

def ordering(F,E):
    O={}
    for i,j in pairs:
        z=F.new();O[i,j]=z;O[j,i]=-z
    for i,j,k in combinations(V,3):
        F.add(-O[i,j],-O[j,k],O[i,k]);F.add(O[i,j],O[j,k],-O[i,k])
    cell={(i,j):F.AND([O[i,j],E[eid(i,j)]]) for i in V for j in V
          if i!=j and E[eid(i,j)]!=-ONE}
    prev=cell
    for n in range(2,6):
        nxt={}
        for (i,j),w in cell.items():
            dest=F.new() if n<5 else -ONE;nxt[i,j]=dest
            for h in V:
                if h==i or h==j:continue
                q=(h,j) if n%2==0 else (i,h)
                if q in prev:F.add(-prev[q],-w,-(O[h,i] if n%2==0 else O[j,h]),dest)
        prev=nxt
    return O
def solve(F,t):
    with Solver(name='g4',bootstrap_with=F.cs,with_proof=True) as S:
        alarm=Timer(t,S.interrupt);alarm.start()
        try:
            a=S.solve_limited(expect_interrupt=True)
            return a,(S.get_model() if a else S.get_proof() if a is False else None)
        finally:alarm.cancel();alarm.join()
def check(F,pr,t):
    end=monotonic()+t
    with Solver(name='m22',bootstrap_with=F.cs) as S:
        ct=0
        for line in (pr or [])+['0']:
            if line.startswith('d'):continue
            if monotonic()>end:return 'replay-timeout',ct
            q=list(map(int,line.split()));assert q.pop()==0
            if S.propagate(assumptions=[-x for x in q])[0]:return 'non-RUP',ct
            ct+=1
            if not q:return 'checked',ct
            S.add_clause(q)

pool=[(k,Q) for Q in sorted(cuts,key=lambda q:(-len(q),q)) for k in range(len(types))]
out=Counter(); lines=0; unknown=[]
for n,(k,Q) in enumerate(pool):
    rem=start+275-monotonic()
    if rem<2:break
    F,E=pigeon(k,Q)
    share=rem/(len(pool)-n)
    ans,res=solve(F,max(.12,min(4,share*.42)))
    phase='unordered'
    if ans is not False:
        O=ordering(F,E);phase='joint'
        ans,res=solve(F,max(.12,min(14,(start+275-monotonic())/(len(pool)-n)-.4)))
    if ans is False:
        s,ct=check(F,res,max(.2,min(3,share*.4)));lines+=ct
    elif ans is None:s='UNKNOWN'
    else:
        model=set(res)
        order=sorted(V,key=lambda i:sum(O[j,i] in model for j in V if i!=j))
        def blue(a,b):return E[eid(a,b)] in model
        nr=sum(all(not blue(i,j) for i,j in combinations(q,2)) for q in combinations(order,5))
        na=sum(all(blue(i,j) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
               for a,b,c,d,e,f in combinations(order,6))
        m=mask(i for i,(a,b) in enumerate(combinations(order,2)) if not blue(a,b))
        assert nr==na==0 and 300-m.bit_count() in (89,90)
        print("CERTIFIED 25-vertex red lex mask",hex(m),300-m.bit_count(),nr,na,flush=True)
        s='SAT'
    out[len(Q),phase,s]+=1
    if s not in ('checked','SAT'):unknown.append((k,Q,s))
    if (n+1)%10==0:print("processed",n+1,"seconds",round(monotonic()-start,1),flush=True)
    if ans:break
print("T11/29 joint totals",dict(out),"unrun",len(pool)-sum(out.values()),
      "RUP additions",lines,"unresolved sample",unknown[:12],
      "T representatives red lex",[hex(mask(h for h,z in enumerate(combinations(T,2)) if G.has_edge(*z))) for G in types],
      "seconds",round(monotonic()-start,1))
```
