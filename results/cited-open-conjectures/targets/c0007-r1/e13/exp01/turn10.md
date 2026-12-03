```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Classify tight and near-tight 18-vertex red neighbourhoods for ALL five
# types of pinned 12-block, not only the s=26 profile. Here a,b are the
# complementary anchors, d_B(a)=6, H=N_R(a), T=N_R(a) intersect N_R(b).
# H=T+b+L, |L|=5. b is blue to all of L and red to all of T.
start = monotonic()
T = tuple(range(12))
L = tuple(range(13,18))
V = tuple(range(18))
b = 12
P = list(combinations(range(5),2))
P12 = list(combinations(T,2))
reps = (0x116b42fa659d2680,0x55295ebb415c780,0x55295ebbc11c780,
        0x55295ebbc15c780,0x214d296d7a16a740)
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u
def mask(it): return sum(1<<i for i in it)
def permute(J,p):
    return sum(1<<P.index(tuple(sorted((p[i],p[j])))) for h,(i,j) in enumerate(P) if J>>h&1)
S5=list(permutations(range(5)))
graphs=[]
seen=set()
for J in range(1,1024):
    if J in seen: continue
    orbit=[permute(J,p) for p in S5]
    seen.update(orbit)
    red=[(i,j) for h,(i,j) in enumerate(P) if J>>h&1]
    cl=[q for q in combinations(range(5),3) if all(e in red for e in combinations(q,2))]
    if any(all(e in red for e in combinations(q,2)) for q in combinations(range(5),4)): continue
    deg=[sum(i in e for e in red) for i in range(5)]
    graphs.append((J,red,cl,deg,[p for p,x in zip(S5,orbit) if x==J]))

def orders(g):
    G=nx.Graph()
    G.add_nodes_from(T)
    G.add_edges_from(e for h,e in enumerate(P12) if g>>h&1)
    aut=[tuple(f[i] for i in T) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    R=[mask(G[v]) for v in T]
    out=[]
    def visit(o,left,stab,right,four):
        if not left:
            out.append(o); return
        todo=left
        while todo:
            u=todo&-todo
            v=u.bit_length()-1
            todo &= ~mask({p[v] for p in stab})
            x=mask(i for i,t in enumerate(o) if not R[v]>>t&1)
            if four&(x^(x&-x)): continue
            h=x&right
            visit(o+(v,),left^u,[p for p in stab if p[v]==v],right|x,
                  four|(x&((1<<max(0,h.bit_length()-1))-1)))
    visit((),4095,aut,0,0)
    return R,out
catalog=[orders(g) for g in reps]
assert sum(len(o) for R,o in catalog)==301

# t_i is the number of blue T-contacts of L_i. A red neighbour set
# inside H is triangle-free, hence has size <=12. Thus t_i>=d_J(i).
# Every red pair needs a union of at least seven contacts, and every
# red triple must cover T. The 13-vertex cap gives t_i<=42-e(T).
cases=[]
for k,g in enumerate(reps):
    et=66-g.bit_count()
    for J,red,tri,deg,aut in graphs:
        for t in product(*(range(d,43-et) for d in deg)):
            eh=et+15-len(red)+sum(t)
            if not 58<=eh<=61: continue
            if any(t[i]+t[j]<7 for i,j in red): continue
            if any(sum(t[i] for i in q)<12 for q in tri): continue
            if any(tuple(t[i] for i in p)<t for p in aut): continue
            cases.append((eh,k,J,t))
cases.sort()
print("shape counts before exact colouring/order tests (e(H),T-type):",
      dict(sorted(Counter((e,k) for e,k,J,t in cases).items())),flush=True)
print("distinct (red J mask, sorted contact counts) at 58 and 59:",
      {e:sorted({(hex(J),tuple(sorted(t))) for h,k,J,t in cases if h==e}) for e in (58,59)},flush=True)

TRUE=1000
class CN:
    def __init__(self):
        self.n=TRUE
        self.cs=[[TRUE]]
    def var(self):
        self.n+=1; return self.n
    def add(self,*q):
        if TRUE not in q: self.cs.append([v for v in q if v!=-TRUE])
    def exact(self,l,k):
        if k==0 or k==len(l):
            for x in l: self.add(x if k else -x)
        else:
            c=CardEnc.equals(lits=l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.cs.extend(c.clauses); self.n=max(self.n,c.nv)

def make(case):
    eh,k,J,t=case
    R,oo=catalog[k]
    F=CN()
    E={}
    def set_edge(i,j,x): E[i,j]=E[j,i]=x
    for i,j in P12: set_edge(i,j,-TRUE if R[i]>>j&1 else TRUE)
    for i in T: set_edge(i,b,-TRUE)
    for h,(i,j) in enumerate(P): set_edge(L[i],L[j],-TRUE if J>>h&1 else TRUE)
    for v,ti in zip(L,t):
        set_edge(b,v,TRUE)
        for u in T: set_edge(u,v,F.var() if ti else -TRUE)
        if ti: F.exact([E[u,v] for u in T],ti)
    for q in combinations(V,4): F.add(*(E[u,v] for u,v in combinations(q,2)))

    # Root T by a red edge i,j. Its opposite singleton cliques have
    # sizes d_R,T(i), d_R,T(j). Exactly the L vertices red to both
    # marks are singleton satellites of b. Across all four anchors
    # there are >=14 singleton satellites; the absent anchor has <=4.
    selectors=[]
    for i,j in P12:
        if not R[i]>>j&1: continue
        di,dj=R[i].bit_count(),R[j].bit_count()
        if min(di,dj)<3: continue
        need=max(2,12-di-dj)
        if need>4: continue
        q=F.var(); selectors.append(q)
        both=[]
        for v in L:
            z=F.var(); both.append(z)
            F.add(-z,-E[i,v]); F.add(-z,-E[j,v]); F.add(z,E[i,v],E[j,v])
        for ss in combinations(both,6-need): F.add(-q,*ss)
        F.add(-q,*[-v for v in both])
    F.add(*selectors)
    return F,E

def ordering(F,E,case):
    eh,k,J,t=case
    O={}
    for i,j in combinations(V,2):
        x=F.var(); O[i,j]=x; O[j,i]=-x
    for i,j,h in combinations(V,3):
        F.add(-O[i,j],-O[j,h],O[i,h]); F.add(O[i,j],O[j,h],-O[i,h])
    sels=[]
    for seq in catalog[k][1]:
        q=F.var(); sels.append(q)
        for i,j in zip(seq,seq[1:]): F.add(-q,O[i,j])
    F.add(*sels)
    for i,j in P:
        p=list(range(5)); p[i],p[j]=p[j],p[i]
        if t[i]==t[j] and permute(J,p)==J: F.add(O[L[i],L[j]])
    cell={}
    for (u,v),x in E.items():
        if x==-TRUE: continue
        if x==TRUE: cell[u,v]=O[u,v]
        else:
            z=F.var(); cell[u,v]=z
            F.add(-x,-O[u,v],z); F.add(-z,x); F.add(-z,O[u,v])
    prev=cell
    for level in range(2,6):
        nxt={}
        for (u,v),d in cell.items():
            n=F.var() if level<5 else -TRUE
            nxt[u,v]=n
            for h in V:
                if h==u or h==v: continue
                other=(h,v) if not level%2 else (u,h)
                if other in prev: F.add(-d,-prev[other],-(O[h,u] if not level%2 else O[v,h]),n)
        prev=nxt
    return O

def solve(F,seconds):
    with Solver(name='g4',bootstrap_with=F.cs,with_proof=True) as S:
        alarm=Timer(seconds,S.interrupt); alarm.start()
        try:
            a=S.solve_limited(expect_interrupt=True)
            return a,(S.get_model() if a else S.get_proof() if a is False else None)
        finally:
            alarm.cancel(); alarm.join()

def replay(F,pr,secs):
    end=monotonic()+secs
    with Solver(name='m22',bootstrap_with=F.cs) as S:
        n=0
        for line in (pr or [])+['0']:
            if line.startswith('d'): continue
            if monotonic()>end: return 'replay-timeout',n
            q=list(map(int,line.split()))
            assert q.pop()==0
            if S.propagate(assumptions=[-x for x in q])[0]: return 'non-RUP',n
            n+=1
            if not q: return 'checked',n
            S.add_clause(q)

counts=Counter(); survivors=defaultdict(list); unknown=[]; proofs=0
for h,case in enumerate(cases):
    eh,k,J,t=case
    if monotonic()-start>276: break
    F,E=make(case)
    a,data=solve(F,.4)
    phase='unordered'
    if a is not False:
        O=ordering(F,E,case)
        a,data=solve(F,3 if eh<=59 else 1.0)
        phase='shared order'
    if a is False:
        status,n=replay(F,data,1.2)
        proofs+=n
        counts[eh,phase+' '+status]+=1
        if status!='checked': unknown.append((case,status))
    elif a is None:
        counts[eh,'UNKNOWN']+=1; unknown.append((case,'solver-timeout'))
    else:
        model=set(data)
        seq=sorted(V,key=lambda v:sum(O[u,v] in model for u in V if u!=v))
        def blue(u,v): return E[u,v] in model
        nr=sum(all(not blue(u,v) for u,v in combinations(q,2)) for q in combinations(seq,4))
        na=sum(all(blue(u,v) for u,v in ((a,f),(c,f),(c,e),(d,e),(d,x)))
               for a,c,d,x,e,f in combinations(seq,6))
        assert nr==na==0 and sum(blue(u,v) for u,v in combinations(seq,2))==eh
        m=mask(i for i,(u,v) in enumerate(combinations(seq,2)) if not blue(u,v))
        survivors[eh].append((k,hex(J),t,hex(m),seq.index(b)))
        counts[eh,'exact witness']+=1
    if h+1==len(cases) or cases[h+1][0]!=eh:
        print("finished budget",eh,{s:n for (e,s),n in counts.items() if e==eh},
              "seconds",round(monotonic()-start,1),flush=True)
print("counts",dict(counts),"unrun by budget",dict(Counter(x[0] for x in cases[sum(counts.values()):])),
      "RUP additions",proofs)
for e in sorted(survivors):
    print("surviving exact types at",e,":",[(k,J,t) for k,J,t,m,bp in survivors[e]][:100])
    print("first explicit ordered H (T type,J,t,18-red-lex-mask,b position):",survivors[e][0])
print("unchecked sample:",unknown[:12],"seconds",round(monotonic()-start,1))
```
