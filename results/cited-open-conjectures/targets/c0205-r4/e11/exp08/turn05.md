```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
import random
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

rng=random.Random(532016)
V=range(20); B=range(5)
L={(5*b+i,10+5*(b^(i==2))+i) for b in (0,1) for i in range(3)}
H=[(10+q,p) for q in range(10) for p in range(10)]
Slist=[sum(1<<v for v in s) for d in range(3) for s in combinations(V,d)]
anchor=[1044,2072,131075,22,11,33344,66080,4384,704,416,28680,13316,19457,18689,8722,852000,655496,327812,688192,295232]
end=monotonic()+261
def bits(m):
    while m:
        z=m&-m; yield z.bit_length()-1; m-=z
def walk(rows,r,A):
    seen=1<<r; w=seen
    while w:
        b=w&-w; w-=b; z=rows[b.bit_length()-1]&A&~seen
        seen|=z; w|=z
    return seen
def transpose(a):
    return tuple(sum(1<<u for u,row in enumerate(a) if row>>v&1) for v in range(len(a)))
def make(a):
    deg=tuple(4-row.bit_count() for row in transpose(a))
    opts={}
    for s in range(32):
        if s.bit_count()>2: continue
        A=31^s
        opts[s]=[x for x in range(32) if x&A==x and
                 all(not (a[u]&A&~x) for u in bits(x))]
    return a,deg,opts
allP=[]
for choice in product(*[list(combinations([v for v in B if v!=u],2+(u>=3))) for u in B]):
    a=tuple(sum(1<<i for i in c) for c in choice)
    if all((walk(a,r,31^s)&7).bit_count()>=3-s.bit_count()
           for s in range(32) if s.bit_count()<=2 for r in bits(31^s)):
        allP.append(a)
pc={a:make(a) for a in allP}
qc={transpose(a):make(transpose(a)) for a in allP}
def getrect(U,T):
    return sum(T<<(10*i) for i in bits(U))
def clutters(bags):
    opts=[g[2] for g in bags]
    Rs=set()
    for s in Slist:
        s0,s1,s2,s3=[s>>(5*i)&31 for i in range(4)]
        for a,b in product(opts[0][s0],opts[1][s1]):
            P=a|b<<5
            l0=(a&3)|(b&4); l1=(b&3)|(a&4)
            T=1023&~(P|s0|s1<<5)
            if not T and not P: continue
            for c,d in product(opts[2][s2],opts[3][s3]):
                if l0&~(c|s2) or l1&~(d|s3): continue
                X=P|c<<10|d<<15
                if X and (X|s)!=(1<<20)-1:
                    R=getrect(c|d<<5,T)
                    if not R: return []
                    Rs.add(R)
    minimal=[]
    for r in sorted(Rs,key=lambda x:(x.bit_count(),x)):
        if not any(z&r==z for z in minimal): minimal.append(r)
    return minimal

def cncard(s,p,l,b,op,gate=None):
    if op=='le' and b>=len(l) or op=='ge' and b<=0: return
    if not 0<=b<=len(l): s.add_clause([] if gate is None else [-gate]); return
    for c in {'eq':CardEnc.equals,'le':CardEnc.atmost,'ge':CardEnc.atleast}[op](
            lits=l,bound=b,vpool=p,encoding=EncType.seqcounter).clauses:
        s.add_clause(c if gate is None else [-gate]+c)

def flow(ds,dt):
    g=nx.DiGraph()
    for i in range(10):
        g.add_edge(20,i,capacity=ds[i]); g.add_edge(10+i,21,capacity=dt[i])
        for j in range(10): g.add_edge(i,10+j,capacity=1)
    return nx.maximum_flow_value(g,20,21,flow_func=nx.algorithms.flow.edmonds_karp)==16

def direct(bags,hs):
    edges=set(L)|{H[i] for i in hs}
    for b,(a,_,_) in enumerate(bags):
        edges.update((5*b+i,5*b+j) for i in B for j in bits(a[i]))
    rows=[sum(1<<v for x,v in edges if x==u) for u in V]
    rev=transpose(rows)
    assert len(edges)==70 and all(rows[v].bit_count()==3+(v>=10) and rev[v].bit_count()==4-(v>=10) for v in V)
    for s in Slist:
        A=((1<<20)-1)^s; r=next(bits(A))
        assert walk(rows,r,A)==walk(rev,r,A)==A
    W={}
    for u,v in sorted(edges):
        rows[u]^=1<<v
        for s in Slist:
            if s>>u&1 or s>>v&1: continue
            X=walk(rows,u,((1<<20)-1)^s)
            if not X>>v&1:
                assert {(i,j) for i,j in edges if X>>i&1 and not (X|s)>>j&1}=={(u,v)}
                W[u,v]=(s,X); break
        rows[u]^=1<<v
    assert edges-{H[i] for i in hs}<=W.keys()
    return len(W)-54,rows,W

def check(bags,opt):
    ds=tuple(4-x.bit_count() for a,_,_ in bags[2:] for x in a)
    dt=bags[0][1]+bags[1][1]
    if not flow(ds,dt): return 'flow',None,None
    forced=sum(1<<i for i in range(100) if ds[i//10] and dt[i%10])
    R=clutters(bags)
    if not R: return 'zero-cut',None,None
    R0=sorted({r&forced for r in R},key=lambda x:(x.bit_count(),x)); R=[]
    for r in R0:
        if not r: return 'zero-cut',None,None
        if not any(z&r==z for z in R): R.append(r)
    p=IDPool()
    with Solver(name='g4') as s:
        a=[p.id() for _ in H]
        for j in range(10):
            cncard(s,p,a[10*j:10*j+10],ds[j],'eq')
            cncard(s,p,a[j::10],dt[j],'eq')
        certs=[[] for _ in H]
        for r in R:
            inds=list(bits(r)); ls=[a[i] for i in inds]; s.add_clause(ls)
            z=p.id()
            cncard(s,p,ls,1,'le',z)
            for i in inds: certs[i].append(z)
        good=[p.id() for _ in H]
        for i,z in enumerate(good):
            s.add_clause([-z,a[i]])
            s.add_clause([-z]+certs[i])
        def solve(d):
            k=p.id(); cncard(s,p,good,d,'ge',k)
            while monotonic()<end:
                s.conf_budget(18000)
                ans=s.solve_limited(assumptions=[k])
                if ans is not True: return ans,None
                M=set(s.get_model()); hs=[i for i in range(100) if a[i] in M]
                G=nx.Graph(); G.add_edges_from([H[i] for i in hs])
                cyc=nx.cycle_basis(G)
                if cyc:
                    for c in cyc:
                        s.add_clause([-a[(max(x,y)-10)*10+min(x,y)] for x,y in zip(c,c[1:]+c[:1])])
                    continue
                n,rows,W=direct(bags,hs); assert n>=d
                if n==16: print('COUNTEREXAMPLE',rows,W,flush=True)
                return True,(n,rows)
            return None,None
        ans,obj=solve(16)
        if ans is not False or not opt: return str(ans),None,obj
        lo=-1; hi=15; att=None
        while lo<hi:
            mid=(lo+hi+1)//2
            ans,obj=solve(mid)
            if ans is None: return 'False',(lo,hi),att
            if ans: lo,rows=obj; att=(lo,rows)
            else: hi=mid-1
        return 'False',(lo,hi),att

a0=[tuple((anchor[5*b+i]>>(5*b))&31 for i in B) for b in range(4)]
print('locally 3-linked labeled bag matrices',len(allP),'of',3456,flush=True)
status=Counter(); opts=Counter(); best=-1
for i in range(512):
    if monotonic()>end-2: break
    a=a0 if not i else [rng.choice(allP),rng.choice(allP),transpose(rng.choice(allP)),transpose(rng.choice(allP))]
    bags=[(pc if j<2 else qc)[v] for j,v in enumerate(a)]
    ans,interval,obj=check(bags,i<40)
    status[ans]+=1
    if interval is not None: opts[interval]+=1
    if obj is not None and obj[0]>best:
        best=obj[0]; print('best',i,obj,flush=True)
    if not i: print('anchor internals, all heavy forests',ans,interval,flush=True)
    if ans=='True': break
print('bag fixed-interior tuples, unrestricted heavy forests',dict(status),
      'optimum intervals (-1 means no strongly 3-connected forest completion)',sorted(opts.items()),flush=True)
```
