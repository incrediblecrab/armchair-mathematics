```python
from itertools import combinations
from collections import Counter
from tempfile import mkdtemp
from pathlib import Path
import time

work = Path(mkdtemp(prefix="p6_m12_"))
engine = r'''
from itertools import combinations
from collections import defaultdict, Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def path6(g, common):
    def extend(u, left, p):
        if len(p)==6:
            return p
        for v in bits(left & g[u]):
            r = extend(v, left ^ (1<<v), p+(v,))
            if r is not None:
                return r
    for u in bits(common):
        r = extend(u, common ^ (1<<u), (u,))
        if r is not None:
            return r

def target(g, s, repaired=None):
    n=len(g)
    allv=(1<<n)-1
    cand=sum(1<<v for v in range(n) if g[v].bit_count()>=s+5)
    if repaired is not None:
        u,v=repaired
        cand &= (g[u]&g[v]) | (1<<u) | (1<<v)
    def rec(cand,common,left,c):
        if common.bit_count()<left+6:
            return
        if not left:
            p=path6(g,common)
            if p is not None:
                return c,p
            return
        while cand.bit_count()>=left:
            z=cand & -cand
            cand ^= z
            u=z.bit_length()-1
            r=rec(cand & g[u],common & g[u],left-1,c+(u,))
            if r is not None:
                return r
    return rec(cand,allv,s,())

def search(d,w,we,rows,extra_perms=(),conflicts=15000):
    # rows[a] is the bit mask of its complement-neighbors in W.
    s=w-(11-d)
    n=12+s
    x=d
    pair=list(combinations(range(d),2))
    pool=IDPool()
    b={p:pool.id() for p in pair}  # positive = present in the HOST core
    q=sum(r.bit_count() for r in rows)
    cap=d*(d+1)//2+q+len(we)-56
    st=Counter()
    if cap<0 or 2*cap<q:
        return 'excluded',st
    F0=[0]*n
    def put(g,u,v):
        g[u]|=1<<v
        g[v]|=1<<u
    for a,r in enumerate(rows):
        put(F0,a,x)
        for v in bits(r):
            put(F0,a,d+1+v)
    for u,v in we:
        put(F0,d+1+u,d+1+v)
    if max(y.bit_count() for y in F0)>d or min(F0)==0:
        return 'excluded',st
    full=(1<<n)-1
    gmax=[full ^ (1<<v) ^ F0[v] for v in range(n)]
    def key(u,v):
        return (u,v) if u<v else (v,u)
    def card(ls,k,lower):
        if (lower and k<=0) or (not lower and len(ls)<=k):
            return []
        if (lower and k>len(ls)) or (not lower and k<0):
            return [[]]
        f=CardEnc.atleast if lower else CardEnc.atmost
        return f(lits=ls,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses

    with Solver(name='cadical195') as sol:
        sol.append_formula(card(list(b.values()),cap,False))
        for a,r in enumerate(rows):
            sol.append_formula(card([b[key(a,i)] for i in range(d) if i!=a],
                                    r.bit_count(),True))
        groups=defaultdict(list)
        for a,r in enumerate(rows):
            groups[r].append(a)
        perms=list(extra_perms)
        for group in groups.values():
            for i,j in zip(group,group[1:]):
                perm=list(range(d))
                perm[i],perm[j]=j,i
                perms.append(perm)
        for perm in perms:
            guard=[]
            for (i,j),l in b.items():
                m=b[key(perm[i],perm[j])]
                if l==m:
                    continue
                sol.add_clause(guard+[-l,m])
                p=pool.id()
                sol.add_clause(guard+[l,m,p])
                sol.add_clause(guard+[-l,-m,p])
                guard=[-p]

        def demand(e):
            u,v=e
            gm=gmax.copy()
            put(gm,u,v)
            gate=[b[e]] if e in b else []
            def add(c):
                sol.add_clause(gate+c)
            def edgecond(i,j):
                if key(i,j)==e:
                    return []
                if i<d and j<d:
                    return [b[key(i,j)]]
                return [] if gm[i]>>j&1 else None
            cand=[i for i in range(n) if gm[i].bit_count()>=s+5 and
                  (i in e or (gm[u]&gm[v])>>i&1)]
            if len(cand)<s:
                add([])
                return
            ce={i:pool.id() for i in cand}
            for c in card(list(ce.values()),s,True):
                add(c)
            for i,j in combinations(cand,2):
                k=edgecond(i,j)
                if k is None or k:
                    add([-ce[i],-ce[j]]+(k or []))
            used=[pool.id() for i in range(n)]
            pos=[[pool.id() for i in range(n)] for z in range(6)]
            for row in pos:
                add(row)
                for c in card(row,1,False):
                    add(c)
            for i in range(n):
                pi=[r[i] for r in pos]
                for c in card(pi,1,False):
                    add(c)
                add([-used[i]]+pi)
                for l in pi:
                    add([-l,used[i]])
                if i in ce:
                    add([-ce[i],-used[i]])
                for j in cand:
                    if i==j:
                        continue
                    k=edgecond(i,j)
                    if k is None or k:
                        add([-used[i],-ce[j]]+(k or []))
            for i in e:
                add([used[i]]+([ce[i]] if i in ce else []))
            for z in range(3,6):
                add([-pos[z][u]])
            for z in range(6):
                for zz in range(6):
                    if abs(z-zz)!=1:
                        add([-pos[z][u],-pos[zz][v]])
            for z in range(5):
                for i in range(n):
                    add([-pos[z][i]]+[pos[z+1][j] for j in bits(gm[i])])
                    add([-pos[z+1][i]]+[pos[z][j] for j in bits(gm[i])])
                for (i,j),l in b.items():
                    if (i,j)!=e:
                        add([-pos[z][i],-pos[z+1][j],l])
                        add([-pos[z][j],-pos[z+1][i],l])

        demands=set()
        fringe=sorted(((i,j) for i in range(n) for j in bits(F0[i])
                       if i<j),key=lambda p:(x not in p,-sum(F0[i].bit_count() for i in p)))
        while True:
            sol.conf_budget(conflicts)
            ans=sol.solve_limited()
            if ans is None:
                return 'budget',st
            if not ans:
                return 'excluded',st
            model=set(sol.get_model())
            g=gmax.copy()
            missing=[]
            for (i,j),l in b.items():
                if l not in model:
                    g[i]^=1<<j
                    g[j]^=1<<i
                    missing.append((i,j))
            st['models']+=1
            wit=target(g,s)
            if wit is not None:
                c,p=wit
                E=list(combinations(c,2))+[(i,j) for i in c for j in p]+list(zip(p,p[1:]))
                sol.add_clause(sorted({-b[key(i,j)] for i,j in E if i<d and j<d}))
                st['contains']+=1
                continue
            for e in fringe+missing:
                if e in demands:
                    continue
                u,v=e
                put(g,u,v)
                wit=target(g,s,e)
                g[u]^=1<<v
                g[v]^=1<<u
                if wit is None:
                    demand(e)
                    demands.add(e)
                    st['failed_repair']+=1
                    break
            else:
                # Independent of the SAT witnesses: recheck every deletion explicitly.
                for u,v in fringe+missing:
                    put(g,u,v)
                    assert target(g,s,(u,v)) is not None
                    g[u]^=1<<v
                    g[v]^=1<<u
                return ('survivor',n,fringe+missing),st
'''
(work/"engine.py").write_text(engine)
exec(engine)

def partitions(total,least=1):
    if not total:
        yield ()
    for i in range(least,total+1):
        for p in partitions(total-i,i):
            yield (i,)+p

def deg10():
    # If W contains an edge, every row uses a one-cover of W.
    # A single edge permits only its two endpoints in W (otherwise an isolate in F).
    # At >=2 edges W must be a star, all rows touching only the center.
    # Center-leaf repair needs an s-clique outside W; x cannot join any A vertex.
    # Thus binom(h,2)<=b<=q+h-1<=9, since s=h and q+h<=10.
    for q in range(7):
        yield ('star',4,q),5,[(0,i) for i in range(1,5)],[1]*q+[0]*(10-q),[]
    for q in range(5,11):
        for p in partitions(q):
            if len(p)<5:
                continue
            rows=[]
            starts=[]
            for i,g in enumerate(p):
                starts.append(len(rows))
                rows.extend([1<<i]*g)
            rows.extend([0]*(10-q))
            perms=[]
            for j in range(len(p)-1):
                if p[j]!=p[j+1]:
                    continue
                perm=list(range(10))
                a,b=starts[j:j+2]
                for z in range(p[j]):
                    perm[a+z],perm[b+z]=b+z,a+z
                perms.append(perm)
            yield ('independent',p),len(p),[],rows,perms

print("workspace",work,flush=True)
cases=list(deg10())
print("d=10 profiles",len(cases),flush=True)
start=time.monotonic()
tot=Counter()
states=Counter()
pending=[]
for i,(label,w,we,rows,perms) in enumerate(cases):
    if time.monotonic()-start>235:
        pending.extend(j for j in range(i,len(cases)))
        break
    outcome,st=search(10,w,we,rows,perms,conflicts=2500)
    tot.update(st)
    if not isinstance(outcome,str):
        print(outcome,flush=True)
        break
    states[outcome]+=1
    if outcome=='budget':
        pending.append(i)
    if (i+1)%10==0:
        print(i+1,dict(states),dict(tot),round(time.monotonic()-start,1),flush=True)
print("d=10 states",dict(states),"checks",dict(tot),"pending profile indices",pending,flush=True)
```
