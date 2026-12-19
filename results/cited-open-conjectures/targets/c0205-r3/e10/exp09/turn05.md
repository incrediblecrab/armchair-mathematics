```python
from itertools import combinations, product
from functools import cache
from collections import Counter
from math import factorial, prod
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Refine the exclusion: determine whether cuts for just ONE rooted
# component fail, even without requiring a common light-arc completion.
# For each ordinary leaf, its incident shore has size >=3: at size two
# the leaf must send to (or receive from) the other shore vertex and both
# separator vertices. The other shore vertex would then have low indegree
# (resp. outdegree), but room for only three outgoing (resp. incoming) arcs.
start = monotonic()
@cache
def trees(n):
    if n == 1: return ((),)
    result = []
    def rec(k, lo, cs):
        if not k: result.append(tuple(cs)); return
        if len(cs)==3: return
        for j in range(lo,k+1):
            for t in trees(j):
                if cs and j==lo and t<cs[-1]: continue
                rec(k-j,j,cs+[t])
    rec(n-1,1,[])
    return tuple(result)

@cache
def aut(t):
    return prod(aut(k) for k in t)*prod(factorial(v) for v in Counter(t).values())

def edgepair(t,u):
    nxt=[5,0]
    def walk(v,side,t):
        out=[]
        for c in t:
            w=nxt[1-side]; nxt[1-side]+=1
            out.append((v,w) if side==0 else (w,v))
            out.extend(walk(w,1-side,c))
        return out
    a=walk(10,0,t); b=walk(10,1,u)
    return (a,b) if nxt==[10,5] else None

light=Counter()
choices=[list(combinations([j for j in range(6) if j!=v],2+(v>=2))) for v in range(5)]
for rows in product(*choices):
    d=[4]*5+[3]
    for row in rows:
        for j in row: d[j]-=1
    if min(d)>=0: light[tuple(sorted(d[:5])),d[5]]+=1
def labelfactor(a, root):
    return light[tuple(sorted(a)),root]*prod(factorial(v) for v in Counter(a).values())
def orbit(e,s=0):
    x,y=e
    return tuple((20 if x==10 else 2*x+i,20 if y==10 else 2*y+(i^s)) for i in (0,1))
def flip(v): return v^1 if v<20 else 20
def leafcount(t): return sum(leafcount(c) for c in t) if t else 1

survivors=[]
cnt=Counter(); weights=Counter()
for i in [5,6,7]:
    for t in trees(i+1):
        for u in trees(11-i):
            if i==5 and u<t: continue
            pair=edgepair(t,u)
            if pair is None: continue
            a,b=pair; E=a+b
            r,c=(Counter(e[k] for e in E) for k in (0,1))
            num=labelfactor([r[x] for x in range(5,10)],r[10])*labelfactor([c[x] for x in range(5)],c[10])
            weight,rem=divmod(num,aut(t)*aut(u))
            assert rem==0
            if weight==0: continue
            if i!=5 or t!=u: weight*=2
            # Component accounting: sum of node slacks = 17 - sum(delta).
            # A physical tree has two ordinary leaves for each base-tree leaf.
            key='reject-leaf' if (2*i+3+2*leafcount(t)>17 or
                                   2*(10-i)+3+2*leafcount(u)>17) else 'pass-leaf'
            cnt[i,key]+=1; weights[i,key]+=weight
            if key=='pass-leaf': survivors.append((i,a,b,weight))
assert sum(weights.values())==416348383104
print("leaf slack, (size,status): (shape reps, labelled bases)",
      {k:(cnt[k],weights[k]) for k in sorted(cnt)},flush=True)

def check(E, selected, mode):
    p=IDPool(); C=[]
    def hi(L,k,gate=None):
        if k>=len(L): return
        if k<0: cs=[[]]
        elif not k: cs=[[-v] for v in L]
        elif k==1 and len(L)<=12: cs=[[-v,-w] for v,w in combinations(L,2)]
        else: cs=CardEnc.atmost(L,bound=k,vpool=p,encoding=EncType.seqcounter).clauses
        C.extend(([-gate]+c if gate is not None else c) for c in cs)
    def lo(L,k,gate=None):
        hi([-v for v in L],len(L)-k,gate)
    heavy=[f for e in E for f in orbit(e)]
    adj={}
    for x,y in heavy:
        a,b=(0,x),(1,y)
        adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    def mass(v,par):
        return 1+2*(v[1]==20)+(len(adj[v])==1)+sum(mass(w,v) for w in adj[v] if w!=par)
    wit={}
    for e in selected:
        f,g=orbit(e); x,y=f
        U,W,S=([p.id() for v in range(21)] for _ in range(3))
        C.extend(([U[x]],[W[y]]))
        for a,b,c in zip(U,W,S): C.extend(([a,b,c],[-a,-b],[-a,-c],[-b,-c]))
        hi(S,2); lo(S,2)
        lo(U,1+mass((0,x),(1,y))); lo(W,1+mass((1,y),(0,x)))
        wit[f]=(U,W)
        wit[g]=tuple([L[flip(v)] for v in range(21)] for L in (U,W))
        for h in heavy:
            if h!=f: C.append([-U[h[0]],-W[h[1]]])
        if mode=='fixed': continue

        # Degree capacity per shore, independent for different vertices
        # and witnesses. An ordinary vertex may use at most one copy of
        # each base neighbor. The root must use both copies of a neighbor.
        for k,(shore,forbidden) in enumerate(((U,W),(W,U))):
            sparse=range(5) if k==0 else range(5,10)
            other=range(5,10) if k==0 else range(5)
            anycopy=[]; bothcopies=[]
            for j in range(10):
                a,b=forbidden[2*j:2*j+2]; h=p.id(); q=p.id()
                C.extend(([-h,-a,-b],[h,a],[h,b],[-q,-a],[-q,-b],[q,a,b]))
                anycopy.append(h); bothcopies.append(q)
            for v in range(21):
                base=v//2
                if base in sparse:
                    # Three light neighbors, at most one across the matching.
                    primary=[anycopy[j] for j in sparse if j!=base]+[-forbidden[20]]
                    lo(primary,2,shore[v])
                    lo(primary+[anycopy[j] for j in other],3,shore[v])
                else:
                    demand=(6 if v==20 else 4)-sum(h[k]==v for h in heavy)
                    if v==20:
                        assert demand%2==0
                        lo([bothcopies[j] for j in other],demand//2,shore[v])
                    else:
                        lo([anycopy[j] for j in other if j!=base],demand,shore[v])
    for f,g in combinations(wit,2):
        for k in (0,1):
            if f[k]==g[k]:
                C.extend([-v,-w] for v,w in zip(wit[f][1-k],wit[g][1-k]))
    with Solver(name='cadical195',bootstrap_with=C) as s:
        s.conf_budget(18000)
        return s.solve_limited()

counts=Counter(); weighted=Counter()
for i,a,b,weight in survivors:
    E=a+b
    label='survives all relaxed tests'
    for mode,selection in [('fixed','larger'),('fixed','smaller'),('fixed','both'),
                           ('capacity','larger'),('capacity','smaller'),('capacity','both')]:
        chosen={'larger':a,'smaller':b,'both':E}[selection]
        r=check(E,chosen,mode)
        if r is False:
            label=mode+' '+selection; break
        if r is None: counts['budget-limited subtests']+=1
    counts[i,label]+=1; weighted[i,label]+=weight
    if monotonic()-start>248: break
print("first conclusive relaxed rejection, or survival:",dict(counts))
print("labelled bases in those buckets:",dict(weighted))
print("processed weight",sum(weighted.values()),"expected",sum(w for _,_,_,w in survivors),
      "elapsed",round(monotonic()-start,1))
```
