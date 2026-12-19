```python
from itertools import combinations as C, combinations_with_replacement as CW, permutations
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer

V = range(25)
pairs = list(C(V,2))
eid = {p:i+1 for i,p in enumerate(pairs)}
def edge(i,j):
    return eid[min(i,j),max(i,j)]
def timed(s,secs):
    clock = Timer(secs,s.interrupt)
    clock.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        clock.cancel()
        clock.join()
        s.clear_interrupt()

maps = [[sum(1<<p[i] for i in range(4) if m>>i&1) for m in range(16)]
        for p in permutations(range(4))]
def templates():
    for profile in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
        seen = set()
        for d in CW([m for m in range(1,16) if m.bit_count()>1],21-sum(profile)):
            if any(profile[i]+sum(m>>i&1 for m in d)!=7 for i in range(4)):
                continue
            t = tuple(1<<i for i in range(4) for _ in range(profile[i]))+d
            seen.add(min(tuple(sorted(mp[m] for m in t)) for mp in maps))
        yield from sorted(seen)

def find_order(blue,secs):
    p = IDPool(start_from=301)
    def lt(i,j):
        return edge(i,j) if i<j else -edge(i,j)
    cnf = []
    for a,b,c in C(V,3):
        cnf.extend([[-lt(a,b),-lt(b,c),lt(a,c)],[lt(a,b),lt(b,c),-lt(a,c)]])
    nb = [{w for w in V if w!=v and edge(w,v) in blue} for v in V]
    # r[layer,e]: e can be the last edge after layer alternating inward steps.
    # Layer 1 shares a right endpoint, layer 2 a left endpoint, and so on.
    r = {(l,e):p.id() for l in (1,2,3) for e in blue}
    for v in V:
        for x,y in permutations(nb[v],2):
            outer,inner = edge(x,v),edge(y,v)
            for l in (1,2,3,4):
                antecedent = [lt(x,y),lt(y,v)] if l%2 else [lt(v,y),lt(y,x)]
                if l>1:
                    antecedent.append(r[l-1,outer])
                cnf.append([-z for z in antecedent]+([r[l,inner]] if l<4 else []))
    with Solver(name='g4',bootstrap_with=cnf) as s:
        ans = timed(s,secs)
        if ans is not True:
            return ans,None
        pos = set(z for z in s.get_model() if z>0)
        order = sorted(V,key=lambda v:sum((lt(u,v)>0)==(abs(lt(u,v)) in pos)
                                         for u in V if u!=v))
        reds = {edge(i,j) for i,j in pairs if edge(order[i],order[j]) not in blue}
        k5 = sum(all(edge(a,b) in reds for a,b in C(T,2)) for T in C(V,5))
        ap = sum(not any(z in reds for z in (edge(a,f),edge(b,f),edge(b,e),edge(c,e),edge(c,d)))
                 for a,b,c,d,e,f in C(V,6))
        assert (k5,ap)==(0,0)
        return True,(hex(sum(1<<(e-1) for e in reds)),len(reds),k5,ap,order)

def explore(t):
    m = (0,0,0,0)+t
    fixed = {}
    for i,j in pairs:
        if i<4:
            fixed[edge(i,j)] = int(j>=4 and bool(m[j]>>i&1))
        elif m[i]==m[j] and m[i].bit_count()==1:
            fixed[edge(i,j)] = 1
    common = [[v for v in V if v not in (i,j) and not fixed[edge(v,i)]
               and not fixed[edge(v,j)]] for i,j in C(range(4),2)]
    if max(map(len,common))>12:
        return 'common>12',None
    pool = IDPool(start_from=301)
    cnf = [[e if b else -e] for e,b in fixed.items()]
    def atmost(ls,k):
        if k<0:
            cnf.append([])
        elif k<len(ls):
            cnf.extend(CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def bound(es,lo,hi):
        base = sum(fixed.get(e,0) for e in es)
        free = [e for e in es if e not in fixed]
        atmost(free,hi-base)
        atmost([-e for e in free],len(free)+base-lo)
    extra = []
    for v in range(4,25):
        es = [edge(v,w) for w in V if w!=v]
        base = sum(fixed.get(e,0) for e in es)
        free = [e for e in es if e not in fixed]
        need = 7-base
        assert need>=0
        atmost([-e for e in free],len(free)-need)
        with ITotalizer(lits=free,ubound=min(len(free),need+5),top_id=pool.top) as tot:
            pool.top = tot.top_id
            cnf.extend(tot.cnf.clauses)
            extra.extend(tot.rhs[need:need+5])
            if len(tot.rhs)>need+5:
                cnf.append([-tot.rhs[need+5]])
    atmost(extra,5)
    for S in common:
        n=len(S)
        es=[edge(i,j) for i,j in C(S,2)]
        bound(es,len(es)-(29 if n==12 else 5*n//2),4*n-10)
        for v in S:
            bound([edge(v,w) for w in S if w!=v],n-1-5,n-1)
    # Adjacent transposition lex leaders, only within a single mask class.
    for i in range(4,24):
        j=i+1
        if m[i]!=m[j]:
            continue
        prev=[]
        for w in V:
            if w in (i,j):
                continue
            a,b=edge(i,w),edge(j,w)
            if a in fixed and b in fixed and fixed[a]==fixed[b]:
                continue
            q=pool.id()
            cnf.extend([prev+[-a,b],prev+[a,b,q],prev+[-a,-b,q]])
            prev=[-q]
    for size,sign in [(5,1),(6,-1)]:
        clauses=set()
        for T in C(V,size):
            ls=[]
            for i,j in C(T,2):
                e=edge(i,j)
                if e in fixed:
                    if fixed[e]==(sign==1):
                        break
                else:
                    ls.append(sign*e)
            else:
                clauses.add(tuple(ls))
        cnf.extend(sorted(clauses))
    with Solver(name='g4',bootstrap_with=cnf) as s:
        ans=timed(s,7)
        if ans is not True:
            return ('graph-UNSAT' if ans is False else 'graph-unknown'),None
        blue={z for z in s.get_model() if 1<=z<=300}
        assert 88<=len(blue)<=90
    ans,obj=find_order(blue,2)
    return ('witness' if ans else 'sample-unorderable' if ans is False else 'sample-order-unknown'),(len(blue),obj)

stats=Counter()
for i,t in enumerate(templates()):
    start=monotonic()
    status,detail=explore(t)
    stats[status]+=1
    print(i, ''.join(format(x,'x') for x in t),status,detail,'sec',round(monotonic()-start,2),flush=True)
    if status=='witness':
        break
print('coverage',dict(stats))
```
