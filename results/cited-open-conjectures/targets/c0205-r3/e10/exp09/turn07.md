```python
from itertools import combinations, product
from functools import cache
from collections import Counter
from math import factorial, prod
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Can a single ordinary leaf rule out each of the 22 remaining shapes?
# Only its own cut is imposed. No cuts on other arcs, disjointness
# clauses, or strong-connectivity clauses enter these feasibility tests.
start = monotonic()
A, B, z = range(5), range(5,10), 10
@cache
def trees(n):
    if n == 1: return ((),)
    res = []
    def walk(k,lo,cs):
        if not k: res.append(tuple(cs)); return
        if len(cs)==3: return
        for j in range(lo,k+1):
            for t in trees(j):
                if cs and j==lo and t<cs[-1]: continue
                walk(k-j,j,cs+[t])
    walk(n-1,1,[])
    return tuple(res)

@cache
def aut(t):
    return prod(aut(k) for k in t)*prod(factorial(v) for v in Counter(t).values())

def rooted_edges(t,u):
    nxt=[5,0]
    def walk(v,s,cs):
        E=[]
        for c in cs:
            w=nxt[1-s]; nxt[1-s]+=1
            E.append((v,w) if s==0 else (w,v))
            E.extend(walk(w,1-s,c))
        return E
    a,b=walk(z,0,t),walk(z,1,u)
    return (a,b) if nxt==[10,5] else None

light=Counter()
for rows in product(*(list(combinations([j for j in range(6) if j!=v],2+(v>=2))) for v in A)):
    d=[4]*5+[3]
    for row in rows:
        for j in row: d[j]-=1
    if min(d)>=0: light[tuple(sorted(d[:5])),d[5]]+=1
def lab(E,s):
    deg=Counter(e[s] for e in E)
    a=tuple(sorted(deg[x] for x in (B if s==0 else A)))
    return light[a,deg[z]]*prod(factorial(v) for v in Counter(a).values())
def orbit(e,s=0):
    x,y=e
    return tuple((20 if x==z else 2*x+i,20 if y==z else 2*y+(i^s)) for i in (0,1))
def leaves(E):
    deg=Counter(v for e in E for v in e)
    return [(e,k) for e in E for k,v in enumerate(e) if v!=z and deg[v]==1]

def onecut(E,e,k,lim):
    p=IDPool(); c=[]; fix=p.id(); c.append([fix])
    cells={a:fix for a in E}
    phys={f:fix for a in E for f in orbit(a)}
    def hi(L,n):
        if n>=len(L): return
        if n<0: c.append([]); return
        if n==0: c.extend([-v] for v in L); return
        if n==1 and len(L)<=12:
            c.extend([-v,-w] for v,w in combinations(L,2)); return
        c.extend(CardEnc.atmost(L,n,vpool=p,encoding=EncType.seqcounter).clauses)
    def eq(L,n):
        hi(L,n); hi([-v for v in L],len(L)-n)
    for x in range(11):
        for y in range(11):
            if x==y or not (x in A or y in B): continue
            h=cells[x,y]=p.id()
            if z in (x,y):
                for f in orbit((x,y)): phys[f]=h
            else:
                h0,h1=p.id(),p.id()
                c.extend(([-h0,h],[-h1,h],[-h,h0,h1],[-h0,-h1]))
                for s,g in enumerate((h0,h1)):
                    for f in orbit((x,y),s): phys[f]=g
    for v in range(11):
        for j,n in [(0,3+(v in B)),(1,3+(v in A))]:
            L=[h for a,h in cells.items() if a[j]==v]
            eq([h for h in L if h!=fix],n-L.count(fix))
    for x in A: hi([cells[x,y] for y in B],1)
    for y in B: hi([cells[x,y] for x in A],1)
    eq([cells[x,y] for x in A for y in B],2)
    U,W,S=([p.id() for _ in range(21)] for _ in range(3))
    f=orbit(e)[0]
    c.extend(([U[f[0]]],[W[f[1]]]))
    for a,b,d in zip(U,W,S): c.extend(([a,b,d],[-a,-b],[-a,-d],[-b,-d]))
    eq(S,2); hi((U,W)[k],lim)
    for (x,y),h in phys.items():
        if (x,y)!=f: c.append([-h,-U[x],-W[y]])
    with Solver(name='cadical195',bootstrap_with=c) as solver:
        solver.conf_budget(180000)
        return solver.solve_limited()

counts=Counter(); weights=Counter(); path=None
for i in [5,6]:
    for t in trees(i+1):
        for u in trees(11-i):
            if i==5 and u<t: continue
            pair=rooted_edges(t,u)
            if pair is None: continue
            a,b=pair; E=a+b
            if any(2*len(C)+3+2*len(leaves(C))>17 for C in pair): continue
            num=lab(E,0)*lab(E,1)*(1+(i!=5 or t!=u))
            w,rem=divmod(num,aut(t)*aut(u)); assert not rem
            if not w: continue
            label='no individual rejection'
            for enhanced in (False,True):
                for C in pair:
                    ll=leaves(C)
                    # Removing a leaf leaves excess 2*i+2 on the other
                    # branch, plus one slack for each other physical leaf.
                    lim=16-2*len(C)-(2*len(ll)-1 if enhanced else 0)
                    for e,k in ll:
                        r=onecut(E,e,k,lim)
                        if r is None: raise RuntimeError(('single cut budget',E,e,lim))
                        if not r:
                            label=('leaf-slack' if enhanced else 'ordinary-excess',lim)
                            break
                    if label!='no individual rejection': break
                if label!='no individual rejection': break
            counts[i,label]+=1; weights[i,label]+=w
            if w==8414025984: path=E
print("single-leaf rejection (size, first rejecting bound): shape and base counts",
      [(k,counts[k],v) for k,v in weights.items()],flush=True)
assert sum(counts.values())==22 and sum(weights.values())==89385508800
assert path and path[4]==(6,2)
print("balanced paths: smallest possible head-side cap, feasibility",
      [(k,onecut(path,(6,2),1,k)) for k in range(5,10)],flush=True)

# Independent, SAT-free replay for the two equal paths. Enumerate every W
# with the specified leaf head in it, then every compatible two-set S.
# After W,S are fixed, a light base arc i->j can be signed iff the
# number of copies of i in U plus the number of copies of j in W is <=2.
# Count the root as two coincident copies for this criterion.
pairs=list(combinations(range(5),2))
Pmask=[(1<<a)|(1<<b) for a,b in pairs]
okmark={(R,d):sum(1<<i for i,M in enumerate(Pmask) if (R&M).bit_count()>=d)
        for R in range(32) for d in range(4)}
@cache
def marks(cols,caps):
    # Bipartite flow feasibility: for every row subset, demand <=
    # sum over columns of min(column demand, adjacent selected rows).
    good=1023
    for R in range(1,32):
        short=3*R.bit_count()-sum(min(n,(a&R).bit_count()) for a,n in zip(cols,caps))
        if short>2: return 0
        if short>0:
            good &= okmark[R,short]
            if not good: return 0
    return good

@cache
def matchpossible(left,right,src,dst):
    for i,(a,b) in enumerate(pairs):
        if not left>>i&1: continue
        for j,(c,d) in enumerate(pairs):
            if right>>j&1 and (
                (src[a]+dst[c]<=2 and src[b]+dst[d]<=2) or
                (src[a]+dst[d]<=2 and src[b]+dst[c]<=2)):
                return True
    return False

sides=[list(A)+[z],list(B)+[z]]
caps=[]
for k,vs in enumerate(sides):
    h=Counter(e[1-k] for e in path)
    caps.append(tuple((3 if v==z else 4)-h[v] for v in vs))
assert all(sum(ns)==13 for ns in caps)
heavy=[f for e in path for f in orbit(e)]
x,y=orbit((6,2))[0]; V=(1<<21)-1
incoming=[0]*21
for a,b in heavy:
    if (a,b)!=(x,y): incoming[b]|=1<<a

def counts_by_size(n):
    cnt=Counter()
    for rest in combinations([v for v in range(21) if v not in (x,y)],n-1):
        T=1<<y; req=incoming[y]
        for v in rest: T|=1<<v; req|=incoming[v]
        req &= ~T
        if req>>x&1 or req.bit_count()>2: continue
        avail=V & ~(T|req|(1<<x))
        dst=tuple(((T>>(2*j))&3).bit_count() for j in range(10))+(2*((T>>20)&1),)
        for extra in combinations([j for j in range(21) if avail>>j&1],2-req.bit_count()):
            S=req
            for j in extra: S|=1<<j
            U=V^(T|S)
            src=tuple(((U>>(2*j))&3).bit_count() for j in range(10))+(2*((U>>20)&1),)
            cnt['fixed-heavy-compatible']+=1
            ca=tuple(sum(1<<j for j in A if j!=v and src[j]+dst[v]<=2) for v in sides[0])
            lm=marks(ca,caps[0])
            if not lm: continue
            cnt['also A-light feasible']+=1
            cb=tuple(sum(1<<(j-5) for j in B if j!=v and src[v]+dst[j]<=2) for v in sides[1])
            rm=marks(cb,caps[1])
            if not rm: continue
            cnt['both light sides feasible']+=1
            if matchpossible(lm,rm,src[:5],dst[5:10]):
                cnt['complete']+=1
    return [cnt[k] for k in ('fixed-heavy-compatible','also A-light feasible',
                             'both light sides feasible','complete')]

for n in range(1,8):
    print("path head-shore size",n,"counts [fixed heavy, +A, +B, +matching]",
          counts_by_size(n), "elapsed",round(monotonic()-start,1),flush=True)
```
