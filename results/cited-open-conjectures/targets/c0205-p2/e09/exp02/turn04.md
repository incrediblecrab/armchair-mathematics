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
D = [(i,i) for i in V]
top = 0
def var():
    global top
    top += 1
    return top

sat = Solver(name="m22")
add = sat.add_clause
X = {e:var() for e in E}
M = {e:var() for e in E+D}
hr,hc,pen = ([var() for i in V] for _ in range(3))

def card(a,b,ge,guard=None):
    global top
    prefix = [] if guard is None else [-guard]
    if (ge and b > len(a)) or (not ge and b < 0):
        add(prefix)
        return
    if (ge and b <= 0) or (not ge and b >= len(a)):
        return
    enc = (CardEnc.atleast if ge else CardEnc.atmost)(
        lits=a,bound=b,top_id=top,encoding=EncType.seqcounter)
    top = max(top,enc.nv)
    for cl in enc.clauses:
        add(prefix+cl)

for side,high in enumerate((hr,hc)):
    for i in V:
        a = [z for e,z in X.items() if e[side]==i]
        card(a,4,True)
        card(a,5,True,high[i])
        card(a,4,False,-high[i])
        a = [z for e,z in M.items() if e[side]==i]
        add(a)
        for u,v in combinations(a,2):
            add([-u,-v])
for (i,j),m in M.items():
    if i!=j:
        add([-m,X[i,j]])
    add([-m,hr[i],hc[j],pen[i]])
total = ITotalizer(lits=pen,ubound=12,top_id=top)
sat.append_formula(total.cnf.clauses)
top = max(top,total.top_id)

# A heavy arc needs a partition L,S,R with only that arc going L -> R.
# An unmatched heavy hub diagonal needs the analogous cycle separator:
# the hub belongs to BOTH sides and up to four other labels can be omitted.
W = {}
for i,j in E+[(h,h) for h in range(4)]:
    if sum(u==i for u,v in E)<=4 or sum(v==j for u,v in E)<=4:
        continue
    g = var()
    guards = [hr[i],hc[j],X[i,j] if i!=j else -M[i,i]]
    for z in guards:
        add([-g,z])
    add([g]+[-z for z in guards])
    L,R,S = ([var() for v in V] for _ in range(3))
    W[i,j] = g,L,R,S
    for v in V:
        add([L[v],R[v],S[v]])
        add([-S[v],-L[v]])
        add([-S[v],-R[v]])
        if i!=j or v!=i:
            add([-L[v],-R[v]])
        else:
            add([g,-R[v]])
        add([g,L[v]])
    add([-g,L[i]])
    add([-g,R[j]])
    card(S,3+(i==j),False)
    for (u,v),z in X.items():
        if (u,v)!=(i,j):
            add([-L[u],-R[v],-z])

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
    return tuple(c)

cuts = [sum(1<<v for v in s) for t in range(4) for s in combinations(V,t)]
def reach(rows,i,live):
    seen = todo = 1<<i
    while todo:
        b = todo & -todo
        new = rows[b.bit_length()-1] & live & ~seen
        todo = (todo^b)|new
        seen |= new
    return seen

livebits = [sum(1<<t for t,s in enumerate(cuts) if not(s>>i&1)) for i in V]
startbits = [sum(1<<t for t,s in enumerate(cuts) if ((F^s)&-(F^s))==1<<i) for i in V]
def failures(rows):
    bad = set()
    for backward,adj in enumerate((rows,incoming(rows))):
        ns = [tuple(bits(z)) for z in adj]
        a = startbits.copy()
        changed = True
        while changed:
            changed = False
            for i in V:
                for j in ns[i]:
                    d = a[i] & livebits[j] & ~a[j]
                    if d:
                        a[j] |= d
                        changed = True
        for i in V:
            d = livebits[i]&~a[i]
            if d:
                t = (d&-d).bit_length()-1
                left = sum(1<<v for v in V if a[v]>>t&1)
                right = F^(cuts[t]|left)
                bad.add((right,left) if backward else (left,right))
    return bad

def minimize_matching(rows):
    B = np.eye(n,dtype=bool)
    for i,z in enumerate(rows):
        for j in bits(z):
            B[i,j] = True
    r,c = B.sum(1).tolist(),B.sum(0).tolist()
    def critical(i,j):
        if min(r[i],c[j])==5:
            return True
        b = 46-r[i]-c[j]
        if b<19:
            return False
        H = B[~B[:,j]][:,~B[i]]
        u,v = lsa(H,maximize=True)
        return b-int(H[u,v].sum())>=19
    assert min(r+c)>=5
    assert all(critical(i,j) for i,z in enumerate(rows) for j in bits(z))
    forced = tuple(h for h in range(4) if not critical(h,h))
    low = np.equal(r,5)[:,None]&np.equal(c,5)[None,:]
    C = np.where(B,low,64)
    for h in forced:
        C[h,:] = 64
        C[h,h] = int(low[h,h])
    u,p = lsa(C)
    cost = int(C[u,p].sum())
    assert cost<=int(low.trace())
    return ((cost,-sum(z>5 for z in r+c),-sum(z-1 for z in r)),
            tuple(rows),tuple(map(int,p)),forced,int(low.trace()))

raw = (18864,1081424,270384,22384,1000,4040,7816,4103,26626,58368,
       106498,233472,237568,458753,753664,3932160,917508,3932160,
       3670017,3145734,2097159,15)
best = minimize_matching(raw)
assert best[0][0]==7 and not failures(raw)

def phases(parent):
    _,rows,p,_,_ = parent
    rev = incoming(rows)
    def sign(v,positive):
        return v if positive else -v
    return ([sign(x,rows[i]>>j&1) for (i,j),x in X.items()]
          + [sign(m,p[i]==j) for (i,j),m in M.items()]
          + [sign(hr[i],rows[i].bit_count()>4) for i in V]
          + [sign(hc[i],rev[i].bit_count()>4) for i in V]
          + [sign(pen[i],rows[i].bit_count()==rev[p[i]].bit_count()==4) for i in V])

ph = phases(best)
sat.set_phases(ph)
assert sat.solve(assumptions=ph[:len(X)+len(M)]+[-total.rhs[7]])
assert not sat.solve(assumptions=ph[:len(X)]+[-total.rhs[6]])
print("calibration: incumbent SAT at seven, UNSAT at six with its arcs fixed;"
      " witness systems",len(W),"variables",top,flush=True)

rng = Random(26014979)
pool = [best]
cnt,joint = Counter(),Counter()
deadline = monotonic()+227
for step in range(12000):
    if monotonic()>deadline or best[0][0]==0:
        break
    parent = best if rng.random()<0.3 else rng.choice(pool)
    key,rows,p,_,_ = parent
    rev = incoming(rows)
    ph = phases(parent)
    sat.set_phases(ph)
    target = [i for i in V if rows[i].bit_count()==rev[p[i]].bit_count()==4]
    target = rng.sample(target,min(len(target),rng.randint(1,4)))
    nodes = set(rng.sample(list(V),rng.randint(1,7)))
    rr,cc = nodes|set(target),nodes|{p[i] for i in target}
    density = rng.choice((0.07,0.12,0.22,0.38,0.65))
    keep = rng.choice((0.0,0.2,0.4,0.65))
    asm = []
    for (i,j),x in X.items():
        local = i in rr or j in cc
        t = rng.random()
        if rows[i]>>j&1:
            if t<keep*(0.6 if local else 1.15):
                asm.append(x)
        elif t>density*(1.8 if local else 0.5):
            asm.append(-x)
    bound = max(0,min(11,best[0][0]+rng.choice((-1,-1,-1,0,0,1))))
    asm.append(-total.rhs[bound])
    if bound>=key[0]:
        diff = [x for (i,j),x in X.items() if not(rows[i]>>j&1) and -x not in asm]
        if not diff:
            continue
        asm.append(rng.choice(diff))
    for rep in range(10):
        sat.conf_budget(rng.choice((440,900,1800)))
        res = sat.solve_limited(assumptions=asm)
        cnt["UNSAT" if res is False else "budget" if res is None else "SAT"] += 1
        if not res:
            break
        model = {v for v in sat.get_model() if v>0}
        a = [0]*n
        for (i,j),x in X.items():
            if x in model:
                a[i] |= 1<<j
        bad = failures(a)
        if bad:
            cnt["non-strong models"] += 1
            for l,r in bad:
                add([x for (i,j),x in X.items() if l>>i&1 and r>>j&1])
            continue
        g = minimize_matching(a)
        assert g[0][0]<=bound
        joint[g[-1],g[0][0]] += 1
        if not any(t[1]==g[1] for t in pool):
            pool.insert(0,g)
            pool.sort(key=lambda t:t[0])
            del pool[36:]
        if g[0]<best[0]:
            best = g
            print("record",step,"original,cost",g[-1],g[0][0],
                  "high sides",-g[0][1],flush=True)
        break
    if step in (99,499,1999):
        print("step",step+1,"solver counts",dict(cnt),"pool",len(pool),
              "best",best[0],flush=True)

def certificate(g):
    key,rows,p,forced,original = g
    a = tuple(sum(1<<j for j in V if i!=j and (rows[i]|1<<i)>>p[j]&1) for i in V)
    rev = incoming(a)
    for s in cuts:
        live = F^s
        b = (live&-live).bit_length()-1
        assert reach(a,b,live)==reach(rev,b,live)==live
    cert = []
    for i,z in enumerate(a):
        for j in bits(z):
            tmp = list(a)
            tmp[i] ^= 1<<j
            if tmp[i].bit_count()==3:
                s = tmp[i]
            elif rev[j].bit_count()==4:
                s = rev[j]^(1<<i)
            else:
                s = next(s for s in cuts if not s&((1<<i)|(1<<j))
                         and not reach(tmp,i,F^s)>>j&1)
            assert s.bit_count()<=3 and not s&((1<<i)|(1<<j))
            assert not reach(tmp,i,F^s)>>j&1
            cert.append((i,j,s))
    ll = tuple(i for i in V if a[i].bit_count()==rev[i].bit_count()==4)
    assert len(ll)==key[0]
    print("best original,cost",original,key[0],"forced",forced,"matching",p,
          "original outmasks",rows,"contracted outmasks",a)
    print("strong deletion sets",len(cuts),"arcs with verified witnesses",len(cert),
          "(4,4) labels",ll)
    if key[0]<=1:
        print("arc witnesses",cert)
print("neighborhoods",step,"solver counts",dict(cnt),
      "strong models (original,cost):count",sorted(joint.items()),flush=True)
certificate(best)
```
