```python
from collections import Counter
from itertools import combinations
from random import Random
from time import monotonic

import numpy as np
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver
from scipy.optimize import linear_sum_assignment as lsa

n = 22
V = range(n)
F = (1 << n) - 1
E = [(i,j) for i in V for j in V
     if ((i < 4) != (j < 4)) or 4 <= i < j <= i+6]
X = {e:i+1 for i,e in enumerate(E)}
M = {e:len(X)+t+1 for t,e in enumerate(E+[(i,i) for i in V])}
top = max(M.values())
def fresh():
    global top
    top += 1
    return top

hr, hc, pen = ([fresh() for _ in V] for _ in range(3))
sat = Solver(name='g4')
def atleast(lits, bound, guard=None):
    global top
    enc = CardEnc.atleast(lits, bound=bound, top_id=top, encoding=EncType.seqcounter)
    top = enc.nv
    for cl in enc.clauses:
        sat.add_clause(cl if guard is None else [-guard]+cl)

for side, high in enumerate((hr,hc)):
    for i in V:
        a = [x for e,x in X.items() if e[side]==i]
        atleast(a,4)
        atleast(a,5,high[i])
        b = [m for e,m in M.items() if e[side]==i]
        sat.add_clause(b)
        for u,v in combinations(b,2):
            sat.add_clause([-u,-v])
for (i,j),m in M.items():
    if i != j:
        sat.add_clause([-m,X[i,j]])
    sat.add_clause([-m,hr[i],hc[j],pen[i]])
total = ITotalizer(lits=pen,ubound=12,top_id=top)
sat.append_formula(total.cnf.clauses)

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a ^= b

def incoming(rows):
    c = [0]*n
    for i,z in enumerate(rows):
        for j in bits(z):
            c[j] |= 1<<i
    return c

cuts = [sum(1<<i for i in s) for d in range(4) for s in combinations(V,d)]
live = [sum(1<<t for t,s in enumerate(cuts) if not (s>>i&1)) for i in V]
starts = [sum(1<<t for t,s in enumerate(cuts) if (F^s)&-(F^s)==1<<i) for i in V]

def bad_cuts(rows,rev):
    result = []
    for backward,adj in enumerate((rows,rev)):
        nbr = [tuple(bits(z)) for z in adj]
        a = starts.copy()
        changed = True
        while changed:
            changed = False
            for i,ns in enumerate(nbr):
                for j in ns:
                    d = a[i] & live[j] & ~a[j]
                    if d:
                        a[j] |= d
                        changed = True
        seen = set()
        for i in V:
            missing = live[i] & ~a[i]
            if missing:
                t = (missing&-missing).bit_length()-1
                if t in seen:
                    continue
                seen.add(t)
                left = sum(1<<j for j in V if a[j]>>t&1)
                right = F ^ (cuts[t] | left)
                result.append((right,left) if backward else (left,right))
    return result

def packing(rows,i,j,k):
    # Unit capacities in a vertex-split network. Return the support of an integral flow.
    a = [1<<(v+n) for v in V] + list(rows)
    if i!=j:
        a[i+n] &= ~(1<<j)
    for _ in range(k):
        prev = [-1]*(2*n)
        prev[i+n] = i+n
        seen = 1<<(i+n)
        q = [i+n]
        for u in q:
            new = a[u]&~seen
            if new>>j&1:
                prev[j] = u
                break
            seen |= new
            for v in bits(new):
                prev[v] = u
                q.append(v)
        if prev[j]<0:
            return None
        v = j
        while v!=i+n:
            u = prev[v]
            a[u] ^= 1<<v
            a[v] |= 1<<u
            v = u
    support = [X[u,v] for u in V for v in bits(rows[u] & ~a[u+n])
               if (u,v)!=(i,j)]
    return support

def critical(B,r,c,i,j):
    if min(r[i],c[j])==5:
        return True
    b = 46-r[i]-c[j]
    if b<19:
        return False
    H = B[~B[:,j]][:,~B[i]]
    u,v = lsa(H,maximize=True)
    return b-int(H[u,v].sum())>=19

def reduce_and_match(rows,rng):
    B = np.eye(n,dtype=bool)
    edges = [(i,j) for i in V for j in bits(rows[i])]
    for i,j in edges:
        B[i,j] = True
    r,c = B.sum(1).tolist(),B.sum(0).tolist()
    a = list(rows)
    rng.shuffle(edges)
    for i,j in edges:
        if not critical(B,r,c,i,j):
            a[i] ^= 1<<j
            B[i,j] = False
            r[i] -= 1
            c[j] -= 1
    forced = tuple(h for h in range(4) if not critical(B,r,c,h,h))
    low = np.equal(r,5)[:,None] & np.equal(c,5)[None,:]
    C = np.where(B,low,64)
    for h in forced:
        C[h,:] = 64
        C[h,h] = int(low[h,h])
    u,p = lsa(C)
    cost = int(C[u,p].sum())
    assert cost<=int(low.trace())
    return ((cost,-sum(z>5 for z in r+c),-sum(z.bit_count() for z in a)),
            tuple(a),tuple(map(int,p)),forced,int(low.trace()))

raw = (18864,1081424,270384,22384,1000,4040,7816,4103,26626,58368,
       106498,233472,237568,458753,753664,3932160,917508,3932160,
       3670017,3145734,2097159,15)
rng = Random(26014979)
best = reduce_and_match(raw,rng)
assert best[0][0]==7 and not bad_cuts(raw,incoming(raw))
pool = [best]
cnt, hist, joint = Counter(), Counter(), Counter()
def insert(g):
    if any(h[1]==g[1] for h in pool):
        return
    pool.insert(0,g)
    pool.sort(key=lambda t:t[0])
    del pool[24:]

def phases(parent):
    _,rows,p,_,_ = parent
    return ([x if rows[i]>>j&1 else -x for (i,j),x in X.items()]
            + [m if p[i]==j else -m for (i,j),m in M.items()])

deadline = monotonic()+237
for step in range(3000):
    if monotonic()>deadline or best[0][0]==0:
        break
    parent = best if rng.random()<0.3 else rng.choice(pool)
    _,rows,p,_,_ = parent
    rev = incoming(rows)
    lowpairs = [i for i in V if rows[i].bit_count()==rev[p[i]].bit_count()==4]
    target = rng.sample(lowpairs,min(len(lowpairs),rng.randint(1,4)))
    nodes = set(rng.sample(list(V),rng.randint(2,8)))
    rr = nodes | set(target)
    cc = nodes | {p[i] for i in target}
    keep_rate = rng.choice((0.18,0.42,0.65))
    add_rate = rng.choice((0.12,0.25,0.48))
    assumptions = []
    for (i,j),x in X.items():
        local = i in rr or j in cc
        t = rng.random()
        if rows[i]>>j&1:
            if t < keep_rate*(0.6 if local else 1.25):
                assumptions.append(x)
        elif t >= add_rate*(1.9 if local else 0.30):
            assumptions.append(-x)
    bound = max(0,min(11,best[0][0] + rng.choice((-1,-1,-1,0,0,1))))
    assumptions.append(-total.rhs[bound])
    sat.set_phases(phases(parent))
    for rep in range(14):
        if monotonic()>deadline:
            break
        sat.conf_budget(440)
        valid = sat.solve_limited(assumptions=assumptions)
        cnt['SAT' if valid else ('UNSAT' if valid is False else 'budget')] += 1
        if not valid:
            break
        model = {v for v in sat.get_model() if v>0}
        a = [0]*n
        for (i,j),x in X.items():
            if x in model:
                a[i] |= 1<<j
        c = incoming(a)
        bad = bad_cuts(a,c)
        if bad:
            cnt['disconnected models'] += 1
            for l,r in bad:
                sat.add_clause([x for (i,j),x in X.items() if l>>i&1 and r>>j&1])
            continue
        cnt['strong models'] += 1
        g = reduce_and_match(a,rng)
        hist[g[0][0]] += 1
        joint[g[-1],g[0][0]] += 1
        insert(g)
        if g[0]<best[0]:
            best = g
            print("record: step, original, objective",step,g[-1],g[0],flush=True)
        if not best[0][0]:
            break
        learned = 0
        for i in V:
            if a[i].bit_count()<=4:
                continue
            for j in bits(a[i]):
                if c[j].bit_count()<=4:
                    continue
                supp = packing(a,i,j,4)
                if supp is not None:
                    sat.add_clause([-X[i,j]]+[-x for x in supp])
                    learned += 1
        for h in range(4):
            if M[h,h] not in model and min(a[h].bit_count(),c[h].bit_count())>4:
                supp = packing(a,h,h,5)
                if supp is not None:
                    sat.add_clause([M[h,h]]+[-x for x in supp])
                    learned += 1
        cnt['packing clauses'] += learned
        if not learned:
            assert g[0][0]<=bound
            break
    if step in (63,255,1023):
        print("neighborhood",step+1,"counts",dict(cnt),"pool best",best[0],flush=True)
print("neighborhoods",step,"counts",dict(cnt),"cost histogram",sorted(hist.items()),
      "strict rematching improvements",sum(v for (o,b),v in joint.items() if b<o))
key,rows,p,forced,original = best
print("best original,cost",original,key[0],"high sides",-key[1],"forced",forced,
      "matching",p,"original outmasks",rows)
after = tuple(sum(1<<j for j in V if i!=j and (rows[i]|1<<i)>>p[j]&1) for i in V)
rev = incoming(after)
assert not bad_cuts(after,rev)
def reach(adj,i,allowed):
    seen = todo = 1<<i
    while todo:
        b = todo&-todo
        new = adj[b.bit_length()-1]&allowed&~seen
        todo = (todo^b)|new
        seen |= new
    return seen

cert = []
for i in V:
    for j in bits(after[i]):
        temp = list(after)
        temp[i] ^= 1<<j
        if temp[i].bit_count()==3:
            s = temp[i]
        elif rev[j].bit_count()==4:
            s = rev[j]^(1<<i)
        else:
            s = next(s for s in cuts if not s&((1<<i)|(1<<j))
                     and not reach(temp,i,F^s)>>j&1)
        assert s.bit_count()<=3 and not s&((1<<i)|(1<<j))
        assert not reach(temp,i,F^s)>>j&1
        cert.append((i,j,s))
ll = tuple(i for i in V if after[i].bit_count()==rev[i].bit_count()==4)
assert len(ll)==key[0]
print("contracted outmasks",after,"strong deletion sets",len(cuts),
      "arcs with verified witnesses",len(cert),"(4,4) labels",ll)
if key[0]<=1:
    print("arc witnesses",cert)
```
