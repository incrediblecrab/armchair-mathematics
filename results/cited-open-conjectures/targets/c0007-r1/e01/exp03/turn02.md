```python
from itertools import combinations as C, combinations_with_replacement as CW
from collections import Counter
from multiprocessing import get_context
from math import comb
from time import monotonic
from random import Random
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

rng = Random(422)
ctx = get_context("fork")
E19 = list(C(range(19), 2))
M19 = 0xaf575f7bfbbf3abff9abfff73ff852ff56fe9bafa0
base = {e for t,e in enumerate(E19) if M19 >> t & 1}

def verify25(red):
    rc = sum(all(e in red for e in C(s,2)) for s in C(range(25),5))
    bp = sum(not any(e in red for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
             for a,b,c,d,e,f in C(range(25),6))
    mask = sum(1 << t for t,e in enumerate(C(range(25),2)) if e in red)
    print("CERT25 red-mask (lex pairs, low bit first)", hex(mask),
          "red edges",len(red),"red K5",rc,"/",comb(25,5),
          "blue AP6",bp,"/",comb(25,6),flush=True)
    assert rc == bp == 0

def saturate(red):
    red = set(red)
    missing = [e for e in E19 if e not in red]
    rng.shuffle(missing)
    adj = [set() for _ in range(19)]
    for a,b in red:
        adj[a].add(b)
        adj[b].add(a)
    for a,b in missing:
        common = adj[a] & adj[b]
        if not any(common & adj[u] & adj[v] for u,v in C(common,2) if v in adj[u]):
            red.add((a,b))
            adj[a].add(b)
            adj[b].add(a)
    return red

def weighted(red):
    # Packet i is a blue clique of size 0..5. Its q-th vertex exists iff x(i,q).
    def x(i,q):
        return 5*i+q
    cnf = [[-x(i,q),x(i,q-1)] for i in range(19) for q in range(2,6)]
    for a,b,c,d,e,f in CW(range(19),6):
        if (a,f) in red or (b,f) in red or (b,e) in red or (c,e) in red or (c,d) in red:
            continue
        counts = Counter((a,b,c,d,e,f))
        if max(counts.values()) <= 5:
            cnf.append([-x(i,q) for i,q in counts.items()])
    at25 = CardEnc.atleast(list(range(1,96)),bound=25,top_id=95,
                           encoding=EncType.cardnetwrk)
    with Solver(name="m22",bootstrap_with=cnf+at25.clauses) as s:
        if not s.solve():
            return False
        pos = set(s.get_model())
    sizes = [sum(x(i,q) in pos for q in range(1,6)) for i in range(19)]
    packet = [i for i,w in enumerate(sizes) for _ in range(w)][:25]
    print("Template SAT; template mask",hex(sum(1<<t for t,e in enumerate(E19) if e in red)),
          "packet sizes used",[packet.count(i) for i in range(19)],flush=True)
    verify25({(i,j) for i,j in C(range(25),2) if (packet[i],packet[j]) in red})
    return True

def templates():
    ids = {e:t for t,e in enumerate(E19,1)}
    clauses = []
    for a,b,c,d,e in C(range(19),5):
        clauses.append([-ids[p] for p in C((a,b,c,d,e),2)])
        clauses.append([ids[p] for p in ((a,e),(b,e),(b,d),(c,d))])
    seen = set()
    with Solver(name="g4",bootstrap_with=clauses) as s:
        red = base
        for trial in range(120):
            for variant in range(4):
                rr = saturate(red)
                if variant >= 2:
                    order = list(range(19))
                    i = rng.randrange(18)
                    order[i],order[i+1] = order[i+1],order[i]
                    rr = {e for e in E19 if tuple(sorted((order[e[0]],order[e[1]]))) in rr}
                key = frozenset(rr)
                if key not in seen:
                    seen.add(key)
                    if weighted(rr):
                        return True
            if trial % 8 == 0:
                print("weighted templates tested",len(seen),flush=True)
            signed = [i if e in red else -i for e,i in ids.items()]
            s.add_clause([-x for x in rng.sample(signed,22)])
            s.set_phases([z if rng.random()>.13 else -z for z in signed])
            if not s.solve():
                break
            pos = set(s.get_model())
            red = {e for e,i in ids.items() if i in pos}
    return False

def compact():
    n = 25
    ids = {e:t for t,e in enumerate(C(range(n),2),1)}
    cnf = [[-ids[e] for e in C(s,2)] for s in C(range(n),5)]
    # At even h the h-path starts at the left endpoint of [i,j]; at odd h,
    # at its right endpoint. The opposite endpoint need not be used.
    state = {}
    top = len(ids)
    for h in range(2,7):
        left = h%2 == 0
        for width in range(h,n+1):
            for i in range(n-width+1):
                j = i+width-1
                top += 1
                z = state[h,i,j] = top
                ip,jp = (i,j-1) if left else (i+1,j)
                if (h,ip,jp) in state:
                    cnf.append([-state[h,ip,jp],z])
                ii,jj = (i+1,j) if left else (i,j-1)
                cnf.append([ids[i,j],z] if h==2 else [ids[i,j],-state[h-1,ii,jj],z])
                if h==6:
                    cnf.append([-z])
    print("Unrestricted compact (25,5,6):",top,"variables",len(cnf),"clauses",flush=True)
    seedmask = 0x55295ebbc1a0570
    seed = {e for t,e in enumerate(C(range(12),2)) if seedmask>>t&1}
    def red_hint(i,j):
        if i==12 or j==12:
            return j-i>4
        if i<12<j:
            return True
        return (i,j) in seed if j<12 else (i-13,j-13) in seed
    with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as s:
        s.set_phases([z if red_hint(*e) else -z for e,z in ids.items()])
        result = s.solve()
        print("compact status",result,s.accum_stats(),flush=True)
        if result:
            pos = set(s.get_model())
            verify25({e for e,z in ids.items() if z in pos})
            return True
        proof = s.get_proof()
    with Solver(name="m22",bootstrap_with=cnf) as ch:
        for i,line in enumerate(proof,1):
            if line.startswith("d"):
                continue
            xs = list(map(int,line.split()))
            assert xs and xs[-1]==0
            c = xs[:-1]
            if ch.propagate(assumptions=[-x for x in c])[0]:
                print("UNVERIFIED non-RUP addition",i,flush=True)
                return False
            if not c:
                print("CHECKED RUP empty clause (25,5,6)",i,flush=True)
                return True
            ch.add_clause(c)
    return False

def run(fn,flag):
    if fn():
        flag.value = 1

for fn,limit in ((templates,115),(compact,166)):
    flag = ctx.Value("i",0)
    p = ctx.Process(target=run,args=(fn,flag))
    p.start()
    p.join(limit)
    if p.is_alive():
        p.terminate()
        p.join()
        print(fn.__name__,"TIME LIMIT",limit,flush=True)
    elif p.exitcode != 0:
        print(fn.__name__,"worker exit",p.exitcode,flush=True)
    if flag.value:
        break
```
