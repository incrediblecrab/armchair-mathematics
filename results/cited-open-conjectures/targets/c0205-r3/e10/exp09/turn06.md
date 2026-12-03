```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Identify the last relaxed survivor independently, and find the smallest
# incompatible bundle of heavy-arc witnesses in that shape.
from functools import cache
from math import factorial, isqrt, prod
from itertools import product

@cache
def trees(n):
    if n==1: return ((),)
    result=[]
    def walk(k,lo,cs):
        if k==0: result.append(tuple(cs)); return
        if len(cs)==3: return
        for j in range(lo,k+1):
            for t in trees(j):
                if cs and j==lo and t<cs[-1]: continue
                walk(k-j,j,cs+[t])
    walk(n-1,1,[])
    return tuple(result)

@cache
def aut(t):
    return prod(aut(k) for k in t)*prod(factorial(v) for v in Counter(t).values())

def forest(t,u):
    nxt=[5,0]; E=[]
    def add(v,s,t):
        for c in t:
            w=nxt[1-s]; nxt[1-s]+=1
            E.append((v,w) if s==0 else (w,v))
            add(w,1-s,c)
    add(10,0,t); add(10,1,u)
    return E if nxt==[10,5] else None

light=Counter()
opts=[list(combinations([v for v in range(6) if v!=i],2+(i>=2))) for i in range(5)]
for rows in product(*opts):
    d=[4]*5+[3]
    for row in rows:
        for j in row: d[j]-=1
    if min(d)>=0: light[tuple(sorted(d[:5])),d[5]]+=1
def lab(E,s):
    deg=Counter(e[s] for e in E)
    a=tuple(sorted(deg[x] for x in (range(5,10) if s==0 else range(5))))
    return light[a,deg[10]]*prod(factorial(v) for v in Counter(a).values())
matches=[]
for t in trees(6):
    for u in trees(6):
        if t>u: continue
        E=forest(t,u)
        if E is None: continue
        val=lab(E,0)*lab(E,1)*(1+(t!=u))
        if val==8414025984*aut(t)*aut(u): matches.append((t,u,E))
print("weight-matched shapes:",matches,flush=True)
assert len(matches)==1
t,u,E=matches[0]
def orbit(e,s=0):
    x,y=e
    return tuple((20 if x==10 else 2*x+i,20 if y==10 else 2*y+(i^s)) for i in (0,1))
heavy=[f for e in E for f in orbit(e)]
def flip(v): return v^1 if v<20 else 20
adj={}
for x,y in heavy:
    a,b=(0,x),(1,y)
    adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
def mass(v,parent,leaf):
    return 1+2*(v[1]==20)+int(leaf and len(adj[v])==1)+sum(mass(w,v,leaf) for w in adj[v] if w!=parent)

def model(mode):
    p=IDPool(); c=[]; fix=p.id(); c.append([fix])
    cells={e:fix for e in E}
    phys={f:fix for f in heavy}
    def atmost(L,n):
        if n>=len(L): return []
        if n<0: return [[]]
        if n==0: return [[-v] for v in L]
        if n==1 and len(L)<=12: return [[-v,-w] for v,w in combinations(L,2)]
        return CardEnc.atmost(L,n,vpool=p,encoding=EncType.seqcounter).clauses
    def atleast(L,n): return atmost([-v for v in L],len(L)-n)
    def eq(L,n): return atmost(L,n)+atleast(L,n)
    for x in range(11):
        for y in range(11):
            if x==y or not (x<5 or 5<=y<10): continue
            v=cells[x,y]=p.id()
            if 10 in (x,y):
                for f in orbit((x,y)): phys[f]=v
            else:
                h,g=p.id(),p.id()
                c.extend(([-h,v],[-g,v],[-v,h,g],[-h,-g]))
                for sign,lit in enumerate((h,g)):
                    for f in orbit((x,y),sign): phys[f]=lit
    for v in range(11):
        for s,d in ((0,3+(5<=v<10)),(1,3+(v<5))):
            L=[lit for e,lit in cells.items() if e[s]==v]
            c.extend(eq([lit for lit in L if lit!=fix],d-L.count(fix)))
    for x in range(5): c.extend(atmost([cells[x,y] for y in range(5,10)],1))
    for y in range(5,10): c.extend(atmost([cells[x,y] for x in range(5)],1))
    c.extend(eq([cells[x,y] for x in range(5) for y in range(5,10)],2))
    act=[p.id() for _ in E]; WIT={}
    for i,e in enumerate(E):
        f,g=orbit(e); x,y=f
        U,W,S=([p.id() for _ in range(21)] for _ in range(3))
        cc=[[U[x]],[W[y]]]
        for a,b,d in zip(U,W,S): cc.extend(([a,b,d],[-a,-b],[-a,-d],[-b,-d]))
        cc.extend(eq(S,2))
        if mode!='bare':
            cc.extend(atleast(U,1+mass((0,x),(1,y),mode=='leaf')))
            cc.extend(atleast(W,1+mass((1,y),(0,x),mode=='leaf')))
        for (v,w),h in phys.items():
            if (v,w)!=f: cc.append([-h,-U[v],-W[w]])
        c.extend([[-act[i]]+l for l in cc])
        WIT[f]=(i,U,W)
        WIT[g]=(i,[U[flip(v)] for v in range(21)],[W[flip(v)] for v in range(21)])
    for e,f in combinations(heavy,2):
        i,*uw=WIT[e]; j,*vw=WIT[f]
        for k in (0,1):
            if e[k]==f[k]:
                c.extend([-act[i],-act[j],-a,-b] for a,b in zip(uw[1-k],vw[1-k]))
    return Solver(name='cadical195',bootstrap_with=c),act,phys,WIT

start=monotonic()
for mode in ('leaf','branch','bare'):
    sol,act,phys,wit=model(mode)
    bad=set(); unknown=set(); best=None; bestrows=None; bestcuts=None
    with sol:
        for k in range(1,11):
            ct=Counter()
            for I in combinations(range(10),k):
                if monotonic()-start>245: break
                M=sum(1<<j for j in I)
                if any(H&M==H for H in bad):
                    ct['implied UNSAT']+=1; continue
                ass=[v if M>>i&1 else -v for i,v in enumerate(act)]
                budget=12000 if mode!='bare' else 2500
                sol.conf_budget(budget)
                r=sol.solve_limited(assumptions=ass)
                ct[str(r)]+=1
                if r is False: bad.add(M)
                if r is None: unknown.add(M)
                if r is True and (best is None or k>len(best)):
                    best=I; m=set(sol.get_model())
                    rows=[0]*21
                    for (x,y),h in phys.items():
                        if h in m: rows[x]|=1<<y
                    bestrows=rows; bestcuts={}
                    for f,(i,U,W) in wit.items():
                        if i not in I: continue
                        um=sum(1<<v for v,h in enumerate(U) if h in m)
                        wm=sum(1<<v for v,h in enumerate(W) if h in m)
                        sm=((1<<21)-1)^um^wm
                        assert sm.bit_count()==2 and um&wm==0
                        crossing=[(x,y) for x in range(21) if um>>x&1
                                  for y in range(21) if (wm&rows[x])>>y&1]
                        assert crossing==[f]
                        bestcuts[f]=(um,sm)
            print(mode,k,dict(ct),"elapsed",round(monotonic()-start,1),flush=True)
            if monotonic()-start>245 or (mode=='bare' and k>=2): break
            if ct['implied UNSAT']==sum(ct.values()): break
    minimal=sorted((tuple(i for i in range(10) if h>>i&1) for h in bad),key=lambda I:(len(I),I))
    print(mode,"new UNSAT bundles",minimal[:65],"total",len(bad),"unknown",len(unknown),
          "largest feasible tested",best,flush=True)
    if mode=='leaf' and best is not None:
        print("rows of feasible cut completion (no connectivity assumed)",bestrows,
              "individual sole crossings and (U,S)",bestcuts,flush=True)
    if monotonic()-start>245: break
```
