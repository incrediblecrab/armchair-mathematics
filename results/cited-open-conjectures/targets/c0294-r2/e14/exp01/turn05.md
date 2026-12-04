```python
from itertools import combinations, permutations, product
from functools import lru_cache
from hashlib import sha256
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, ITotalizer
import json, time

V = range(15)
bounds = ((0,1,6),(0,3,3),(0,5,0),(1,1,2),(1,2,0))

def partitions(n, top=15):
    if not n:
        yield ()
    for k in range(min(n,top),2,-1):
        for suffix in partitions(n-k,k):
            yield (k,)+suffix

@lru_cache(None)
def necklaces(n):
    # Between deleted vertices, B must precede A: A -> B is forbidden.
    out = {(0,)*n, (1,)*n}
    for t in (1,2):
        for lens in product(range(n),repeat=t):
            if sum(lens) != n-t:
                continue
            for bs in product(*(range(d+1) for d in lens)):
                w = sum(((2,)+(1,)*b+(0,)*(d-b) for d,b in zip(lens,bs)),())
                out.add(min(w[j:]+w[:j] for j in range(n)))
    return sorted(out)

def words(p, i=0, left=2, old=(), seq=()):
    if i == len(p):
        if not left and 1 <= seq.count(0) <= 6:
            yield seq
        return
    for w in necklaces(p[i]):
        t = w.count(2)
        if t > left or (i and p[i]==p[i-1] and w<old) or seq.count(0)+w.count(0)>6:
            continue
        yield from words(p,i+1,left-t,w,seq+w)

def cycle_lengths(s):
    seen = set()
    sizes = []
    for i in V:
        if i not in seen:
            k = 0
            while i not in seen:
                seen.add(i)
                k += 1
                i = s[i]
            sizes.append(k)
    return tuple(sorted(sizes,reverse=True))

def formula(p):
    g = IDPool()
    d = {(i,j):g.id() for i in V for j in V if i!=j}
    e = {}
    f = []
    for i,j in combinations(V,2):
        a,b = d[i,j],d[j,i]
        c = e[i,j] = e[j,i] = g.id()
        f.extend(([a,b,c],[-a,-b],[-a,-c],[-b,-c]))
    for i,j,k in combinations(V,3):
        a,b,c = e[i,j],e[i,k],e[j,k]
        f.extend(([-a,-b,c],[-a,-c,b],[-b,-c,a]))
    for i in V:
        f.extend(CardEnc.equals([e[i,j] for j in V if j!=i],2,vpool=g).clauses)
    s = []
    for n in p:
        a = len(s)
        s.extend(list(range(a+1,a+n))+[a])
    assert cycle_lengths(s)==p
    f.extend([d[i,s[i]]] for i in V)
    flags = {h:[] for h in (3,4,5)}
    for i in V:
        r = {h:g.id() for h in flags}
        for h in flags:
            flags[h].append(r[h])
        f.extend(([-r[3],r[4]],[-r[4],r[5]]))
        for arr in ([d[i,j] for j in V if j!=i],[d[j,i] for j in V if j!=i]):
            prev = {}
            for j,x in enumerate(arr):
                cur = {}
                for k in range(1,min(5,j+1)+1):
                    z = cur[k] = g.id()
                    stem = [-z]+([prev[k]] if k in prev else [])
                    f.append(stem+[x])
                    if k>1:
                        f.append(stem+[prev[k-1]])
                prev = cur
            f.append([prev[2]])
            for h in flags:
                f.append([r[h],prev[h]])
    sel = [g.id() for _ in bounds]
    f.append(sel)
    for h in flags:
        caps = [sum(t[:h-2]) for t in bounds]
        with ITotalizer(lits=flags[h],ubound=max(caps),top_id=g.top) as it:
            f.extend(it.cnf.clauses)
            g.top = it.top_id
            f.append([-it.rhs[max(caps)]])
            for z,c in zip(sel,caps):
                f.append([-z,-it.rhs[c]])
    for k in (2,3,4):
        for ii in combinations(V,k):
            for pp in permutations(ii):
                if any(i==j for i,j in zip(ii,pp)):
                    continue
                aa = [(i,s[j]) for i,j in zip(ii,pp)]
                if any(i==j or s[j]==i for i,j in aa):
                    continue
                sp = s.copy()
                for i,j in aa:
                    sp[i] = j
                ns = cycle_lengths(sp)
                if ns[-1]>=3 and (len(ns)<len(p) or (len(ns)==len(p) and ns>p)):
                    f.append([-d[i,j] for i,j in aa])
    return f,d

def replay(cn,proof):
    dig = sha256()
    n = 0
    with Solver(name='m22', bootstrap_with=cn) as ck:
        for line in proof:
            if line.startswith('d '):
                continue
            cl = list(map(int,line.split()))
            assert cl.pop()==0
            assert not ck.propagate(assumptions=[-x for x in cl])[0], ("not RUP",n,line)
            ck.add_clause(cl)
            dig.update((line+"\n").encode())
            n += 1
            if not cl:
                return n,dig.hexdigest()
        assert not ck.propagate()[0], "no final unit conflict"
        dig.update(b"0\n")
        return n+1,dig.hexdigest()

def hamilton_count(rows):
    incoming = [sum(1<<j for j in V if rows[j]>>i&1) for i in V]
    @lru_cache(None)
    def paths(m,j):
        if j==0:
            return int(m==1)
        rem = m^(1<<j)
        pr = rem & incoming[j]
        ans = 0
        while pr:
            b = pr & -pr
            pr -= b
            ans += paths(rem,b.bit_length()-1)
        return ans
    return sum(paths(32767,j) for j in V if rows[j]&1)

shapes = [p for p in partitions(15) if len(p)>1]
first = [(5,4,3,3),(4,4,4,3),(3,3,3,3,3)]
records = []
started = time.monotonic()
for p in first+[p for p in shapes if p not in first]:
    base,d = formula(p)
    ws = list(words(p))
    dig = sha256()
    total = peak = 0
    for j,w in enumerate(ws):
        if time.monotonic()-started > 278:
            print("TIME LIMIT before",p,j,"closed:",records,flush=True)
            raise SystemExit
        cn = base+[[-d[i,k]] for i in V if w[i]==0 for k in V if w[k]==1]
        with Solver(name='g4',bootstrap_with=cn,with_proof=True) as sol:
            sol.conf_budget(300000)
            ans = sol.solve_limited()
            if ans is None:
                print("UNRESOLVED",p,j,w,flush=True)
                raise SystemExit
            if ans:
                pos = set(sol.get_model())
                rows = [sum(1<<k for k in V if k!=i and d[i,k] in pos) for i in V]
                m = [min(x.bit_count(),12-x.bit_count()) for x in rows]
                print("MODEL",p,j,w,"outmasks",rows,"semidegrees",m,"weight",
                      sum((16,16,8,3,2,0,0)[x] for x in m),
                      "exact Hamilton cycles rooted at 0:",hamilton_count(rows),flush=True)
                raise SystemExit
            proof = sol.get_proof()
        n,h = replay(cn,proof)
        total += n
        peak = max(peak,n)
        dig.update(bytes(w)+n.to_bytes(8,'big')+bytes.fromhex(h))
    row = (p,len(ws),total,peak,dig.hexdigest())
    records.append(row)
    print("ALL SINGLETONS REPLAYED",row,"elapsed",round(time.monotonic()-started,1),flush=True)
assert len(records)==16 and sum(r[1] for r in records)==1624
print("TOTAL proofs, RUP additions, aggregate digest:",
      sum(r[1] for r in records),sum(r[2] for r in records),
      sha256(json.dumps(sorted(records),separators=(',',':')).encode()).hexdigest())
```
