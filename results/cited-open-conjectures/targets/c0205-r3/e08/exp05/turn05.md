```python
from collections import Counter
from itertools import combinations, permutations
from time import monotonic
from pysat.solvers import Cadical195

# Independent partition: fix the matching 0->5,1->6 and classify the
# six actual terminal contacts, not the private heavy graph. No tree
# generation, acyclicity test, leaf bound, or projection of witnesses.
A,B,T=range(5),range(5,10),range(10,13)
def swap(*pairs):
    a=list(range(10))
    for x,y in pairs: a[x],a[y]=a[y],a[x]
    return a
gens=[swap((0,1),(5,6)),swap((2,3)),swap((3,4)),swap((7,8)),swap((8,9))]
def images(c):
    for g in gens:
        yield tuple(sorted((g[x],g[y]) for x,y in c))
    yield tuple(sorted(((y+5)%10,(x+5)%10) for x,y in c))
seen=set()
cases=[]
for P in combinations(range(10),3):
    for Q in permutations(range(10),3):
        c=tuple(zip(P,Q))
        if c in seen: continue
        seen.add(c)
        todo=[c]; size=0
        while todo:
            u=todo.pop(); size+=1
            for v in images(u):
                if v not in seen:
                    seen.add(v); todo.append(v)
        cases.append((c,size))
assert len(seen)==86400
print("contact orbits",len(cases),"labeled sorted-incoming port patterns",len(seen),flush=True)

def build(c):
    C=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(ls):
        if 1 not in ls: C.append([l for l in ls if l!=-1])
    def atmost(ls,k):
        k-=ls.count(1)
        ls=[l for l in ls if abs(l)>1]
        if k<0: C.append([])
        elif k<len(ls): C.extend([[-l for l in z] for z in combinations(ls,k+1)])
    def exact(ls,k):
        atmost(ls,k); atmost([-l for l in ls],len(ls)-k)
    def either(ls):
        ls=[l for l in ls if l!=-1]
        if not ls: return -1
        if len(ls)==1: return ls[0]
        v=var(); add([-v]+ls)
        for l in ls: add([v,-l])
        return v

    # In a passing glue, orient each private heavy edge to the endpoint
    # on its terminal-free witness shore. The other shore contains every
    # outside private vertex. By Lemma 2.1 each private endpoint can be
    # selected at most once, counting its heavy port contact (witness:
    # delete the other two terminals). There are exactly 10 such edges
    # counting contacts, so every private endpoint has precisely one slot.
    roots={p for p,q in c if p>=5}|{q for p,q in c if q<5}
    slots={}
    for x in range(10):
        if x not in roots:
            slots[x]={y:var() for y in (A if x>=5 else B)}
            exact(list(slots[x].values()),1)
    def h(x,y):
        return slots.get(x,{}).get(y,-1)
    d={(0,5):1,(1,6):1}
    for G in (A,B):
        for x in G:
            for y in G:
                if x!=y: d[x,y]=var()
    for b in B:
        for a in A:
            l,r=h(b,a),h(a,b)
            add([-l,-r])
            v=either([l,r])
            if v!=-1: d[b,a]=v
    for t,(p,q) in zip(T,c):
        d[p,t]=d[t,q]=1
    for t in T:
        for u in T:
            if t!=u: d[t,u]=1
    for i in range(10):
        exact([v for (u,w),v in d.items() if u==i],3+(i in B))
        exact([v for (u,w),v in d.items() if w==i],3+(i in A))

    core={(u,w):l for (u,w),l in d.items() if max(u,w)<10}
    for p,q in c: core[p,10]=core[10,q]=1
    # Cheap unconditional connectivity cuts in the core.
    for G,rev in ((A,False),(B,True)):
        for k in range(2,6):
            for U in combinations(G,k):
                cols={}
                for j in range(11):
                    if j not in U:
                        L=[core.get((j,i) if rev else (i,j),-1) for i in U]
                        cols[j]=[l for l in L if l!=-1]
                forced={j for j,L in cols.items() if 1 in L}
                if len(forced)>2: continue
                opt=[j for j,L in cols.items() if L and j not in forced]
                k2=2-len(forced)
                if len(opt)<=k2: add([]); continue
                for st in combinations(opt,k2):
                    add([l for j in opt if j not in st for l in cols[j]])

    F={x:[var() for _ in range(10)]+[-1]*3 for x in slots}
    S={x:[var() for _ in range(13)] for x in slots}
    for x in slots:
        f,s=F[x],S[x]
        add([f[x]])
        atmost(s,2)
        for i in range(10): add([-s[i],-f[i]])
        for y,g in slots[x].items():
            add([-g,-f[y]]); add([-g,-s[y]])
            if y in slots:
                for i in range(10): add([-g,-f[i],F[y][i],S[y][i]])
        for (u,v),l in d.items():
            a,b=(u,v) if x>=5 else (v,u)
            if a<10:
                add([-f[a],-l,f[b],s[b],h(x,b) if a==x else -1])
    for p in range(10):
        cand=[x for x in slots if p in slots[x]]
        for x,y in combinations(cand,2):
            for i in range(10):
                add([-h(x,p),-h(y,p),-F[x][i],-F[y][i]])
    return C,core,d

def cuts(n,arc,pos):
    R=[0]*n
    for (x,y),l in arc.items():
        if l in pos: R[x]|=1<<y
    out=set()
    for k in (0,1,2):
        for st in combinations(range(n),k):
            live=((1<<n)-1)^sum(1<<j for j in st)
            for x in range(n):
                if not live>>x&1: continue
                seen=todo=1<<x
                while todo:
                    b=todo&-todo
                    todo-=b
                    add=R[b.bit_length()-1]&live&~seen
                    seen|=add; todo|=add
                if seen!=live:
                    out.add(frozenset(l for (u,v),l in arc.items()
                                      if seen>>u&1 and (live^seen)>>v&1))
    return out

def solve(c,budget):
    C,core,d=build(c)
    with Cadical195(bootstrap_with=C) as sol:
        for rnd in range(25):
            sol.conf_budget(budget)
            s=sol.solve_limited()
            if s is None: return "budget",rnd
            if not s: return "UNSAT",rnd
            pos={v for v in sol.get_model() if v>0}
            bad=cuts(11,core,pos)|cuts(13,d,pos)
            if not bad:
                return "PASS",[e for e,l in d.items() if l in pos]
            for cl in bad:
                assert 1 not in cl
                sol.add_clause(list(cl))
        return "roundlimit",25

start=monotonic()
pending=list(range(len(cases)))
counts=Counter(); weighted=Counter(); rounds=Counter()
for budget in (300,2000,12000):
    rem=[]
    for j,i in enumerate(pending):
        if monotonic()-start>232:
            rem.extend(pending[j:])
            break
        c,w=cases[i]
        # Removing the two matching tails must leave an A->port;
        # removing the two matching heads must leave a port->B.
        if not any(p in (2,3,4) for p,q in c) or not any(q in (7,8,9) for p,q in c):
            outcome="matching cut"
        else:
            outcome,r=solve(c,budget)
            if outcome=="PASS":
                print("PASS",i,c,r,flush=True)
                raise SystemExit
            if outcome!="UNSAT":
                rem.append(i); continue
            rounds[r]+=1
        counts[outcome]+=1; weighted[outcome]+=w
    pending=rem
    print("budget",budget,"resolved",dict(counts),"labeled",dict(weighted),
          "remaining",len(pending),"sec",round(monotonic()-start,1),flush=True)
    if not pending or monotonic()-start>232: break
print("lazy rounds for UNSAT",dict(rounds))
print("unresolved",pending if len(pending)<=250 else pending[:40])
```
