```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
end = start + 280
order9 = (0, 8, 1, 7, 2, 6, 3, 5, 4)
edges9 = [tuple(sorted(t)) for t in zip(order9, order9[1:])]
good = {9: {w for w in range(512)
            if any(not (w >> a & 1) and (w >> b & 1) for a,b in edges9)}}
for m in range(10, 17):
    good[m] = {w for w in range(1 << m)
               if all(((w & ((1 << i)-1)) | ((w >> (i+1)) << i)) in good[m-1]
                      for i in range(m))}

def instance(n, q):
    E = {ab:i for i,ab in enumerate(combinations(range(1,n+1),2),1)}
    top = T = len(E)+1
    cl = [[T]]
    def var():
        nonlocal top
        top += 1
        return top
    def add(*ls):
        if T not in ls and not any(-a in ls for a in ls):
            cl.append(list(dict.fromkeys(a for a in ls if a != -T)))
    def gate(a,b,c):
        if a == T: return T
        if -T in (b,c) or b == -c: return a
        if b == T: b,c = c,b
        if c == T or b == c:
            if a == -T or a == b: return b
            if a == -b: return T
        v = var()
        add(-a,v); add(-b,-c,v); add(-v,a,b); add(-v,a,c)
        return v
    def cap(xs,k):
        nonlocal top
        if k >= len(xs): return
        if k < 0: add(); return
        enc = CardEnc.atmost(lits=xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        cl.extend(enc.clauses)
    @lru_cache(None)
    def D(left,k,i,j):
        if j-i+1 < k: return -T
        if k == 1: return T
        if left:
            return gate(D(True,k,i,j-1),-E[i,j],D(False,k-1,i+1,j))
        return gate(D(False,k,i+1,j),-E[i,j],D(True,k-1,i,j-1))
    add(-E[1,2]); add(-E[q,n])
    for i in range(1,q): add(E[i,n])
    cap([E[i,n] for i in range(q+1,n)],17-q)
    for i in range(max(q+1,3),n):
        h = D(True,7,i,n-1)
        add(-E[i,n],h); add(E[i,n],-h)
    for i in range(3,n): add(-D(True,9,i,n))
    for a,b,c,d in combinations(range(1,n+1),4):
        if (a,b) != (1,2): add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
    seen = -T
    units = {}
    H6 = []
    for j in range(3,n+1):
        h6,h8 = D(False,6,3,j),D(False,8,3,j)
        if h6 != -T: H6.append(h6)
        x,y = E[1,j],E[2,j]
        add(-h8,x); add(-h8,y); add(-seen,x,y)
        if j<n:
            add(-x,h8,seen); add(-y,h6,seen); add(-x,-y,h8)
        hit = gate(-T,h6,-y)
        units[j] = [hit,-seen]
        seen = gate(seen,hit,T)
    add(seen)
    cap([-h for h in H6], len(H6)-(n-2-17))
    for v in (1,2,n):
        U = list(range(v+1,n+1))+list(range(1,v))
        sink = {u:var() for u in U}
        def edge(a,b): return E[min(a,b),max(a,b)]
        for a,b in combinations(U,2):
            add(-edge(v,a),-edge(a,b),sink[b])
            add(-edge(v,b),-edge(a,b),-sink[a])
        for sign in (-1,1):
            cap([gate(-T,edge(v,a),sign*sink[a]) for a in U],8)

    # In the red-neighbour prefix of n, every actual red edge goes from
    # a source to a later sink. Compute what even the maximal red template
    # cannot avoid, rather than only testing whether its word is admissible.
    m = q-1
    if m >= 9:
        U = range(1,m+1)
        ib = {ab:t for t,ab in enumerate(combinations(U,2))}
        masks = [sum(1 << ib[s[a],s[b]] for a,b in edges9)
                 for s in combinations(U,9)]
        bit_to_edge = {1<<t:E[ab] for ab,t in ib.items()}
        for j in range(m+1,n+1):
            prior = -T
            for i in U:
                add(-prior,-D(True,7,i,m),E[i,j])
                prior = gate(prior,-E[i,j],T)
        selectors = []
        num_forced = []
        for w in sorted(good[m]):
            z = var()
            selectors.append(z)
            for i in U:
                add(-z,sink[i] if w>>(i-1)&1 else -sink[i])
            rm = sum(1<<t for (a,b),t in ib.items()
                     if not (w>>(a-1)&1) and (w>>(b-1)&1) and (a,b)!=(1,2))
            forced = set()
            for mask in masks:
                s = rm & mask
                assert s
                if s & (s-1) == 0: forced.add(s)
            for s in sorted(forced): add(-z,bit_to_edge[s])
            num_forced.append(len(forced))
            @lru_cache(None)
            def possible(left,k,i,j):
                if j-i+1 < k: return False
                if k == 1: return True
                blue = not (rm >> ib[i,j] & 1)
                if left:
                    return possible(True,k,i,j-1) or (blue and possible(False,k-1,i+1,j))
                return possible(False,k,i+1,j) or (blue and possible(True,k-1,i,j-1))
            for i in U:
                if possible(True,7,i,m): add(-z,D(True,7,i,m))
                for k in (6,8):
                    if possible(False,k,3,i): add(-z,D(False,k,3,i))
            possible.cache_clear()
        add(*selectors)
        print("prefix",m,"words",len(selectors),"mandatory internal red edges per word: min/max/sum",
              min(num_forced),max(num_forced),sum(num_forced),flush=True)
    D.cache_clear()
    return cl,top,E,units

def audit(cl,proof,deadline):
    k = 0
    with Solver(name='m22',bootstrap_with=cl) as v:
        for line in proof + ['0']:
            if line.startswith('d '): continue
            c = list(map(int,line.split()))
            assert c.pop() == 0
            ok,_ = v.propagate(assumptions=[-a for a in c])
            if ok: return "NOT-RUP",k,c[:10]
            k += 1
            if not c: return "CHECKED-EMPTY",k
            v.add_clause(c)
            if k%1024 == 0 and monotonic()>deadline: return "UNCHECKED-TIMEOUT",k

def cert(n,E,model):
    pos = set(model)
    r = {ab:int(v in pos) for ab,v in E.items()}
    rows = [sum(r[i,j]<<(j-i-1) for j in range(i+1,n+1)) for i in range(1,n+1)]
    mc = sum(r[a,b] and r[b,c] and r[c,d] and r[a,d]
             for a,b,c,d in combinations(range(1,n+1),4))
    ap = sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d,g] or r[d,f] or r[e,f])
             for a,b,c,d,e,f,g,h,i in combinations(range(1,n+1),9))
    print("ROWS"," ".join(f"{x:x}" for x in rows),"red,MC4,AP9",sum(r.values()),mc,ap,flush=True)
    assert mc == ap == 0

for q,p,solve_time,check_time in [(15,None,44,55),(14,None,68,72),
                                  (13,None,42,45),(13,27,17,18),(12,27,15,20)]:
    if end-monotonic()<12: break
    cl,top,E,units = instance(28,q)
    if p is not None: cl.extend([a] for a in units[p])
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as s:
        timer = Timer(max(1,min(solve_time,end-monotonic()-5)),s.interrupt)
        timer.start()
        try: ans = s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join(); s.clear_interrupt()
        print("q,p",q,p if p is not None else "ANY-FINITE",
              {True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
              "conflicts",s.accum_stats()['conflicts'],flush=True)
        if ans:
            cert(28,E,s.get_model())
            break
        if ans is False:
            proof = s.get_proof()
            cnf = sha256(f"p cnf {top} {len(cl)}\n".encode())
            for c in cl: cnf.update((" ".join(map(str,c))+" 0\n").encode())
            ph = sha256()
            for line in proof: ph.update((line+"\n").encode())
            print("CNF",cnf.hexdigest(),"proof",ph.hexdigest(),flush=True)
            print("audit",audit(cl,proof,min(end,monotonic()+check_time)),flush=True)
            del proof
```
