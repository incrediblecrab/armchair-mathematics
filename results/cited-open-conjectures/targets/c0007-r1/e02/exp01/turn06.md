```python
from itertools import combinations
from math import comb
from random import Random
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
rng = Random(42206)
seed12 = int("55295ebbc1a0570",16)
seed25 = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)

def instance(n,k):
    E = {p:v for v,p in enumerate(combinations(range(n),2),1)}
    C = [[E[p] for p in combinations(A,2)] for A in combinations(range(n),k)]
    top = len(E)
    # Meet at the middle edge (b,e). Outer witness a,f,b and
    # inner witness e,c,d are independent because a<b<c<d<e<f.
    def gate(xs, conjunction):
        nonlocal top
        xs = [x for x in xs if x]
        if len(xs)<2: return xs[0] if xs else 0
        top += 1
        z = top
        if conjunction:
            C.extend([-z,x] for x in xs)
            C.append([z,*(-x for x in xs)])
        else:
            C.extend([z,-x] for x in xs)
            C.append([-z,*xs])
        return z
    out_pair, in_pair = {},{}
    for f in range(n):
        prior = 0
        for b in range(f):
            v = E[b,f]
            out_pair[b,f] = gate((prior,v),True) if prior else 0
            prior = gate((prior,v),False)
    for c in range(n):
        prior = 0
        for e in range(c+1,n):
            v = E[c,e]
            in_pair[c,e] = gate((prior,v),True) if prior else 0
            prior = gate((prior,v),False)
    outer = {}
    for b in range(n):
        seen = 0
        for e in reversed(range(b+1,n)):
            outer[b,e] = seen
            seen = gate((seen,out_pair[b,e]),False)
    for e in range(n):
        seen = 0
        for b in reversed(range(e)):
            if seen and outer[b,e]:
                C.append([-E[b,e],-outer[b,e],-seen])
            seen = gate((seen,in_pair[b,e]),False)
    return E,C,top

def audit(n,k,m):
    red = {p for t,p in enumerate(combinations(range(n),2)) if m>>t&1}
    K = sum(all(p in red for p in combinations(A,2)) for A in combinations(range(n),k))
    P = sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in combinations(range(n),6))
    return K,P

def mask(s,E):
    pos = set(s.get_model())
    return sum(1<<(v-1) for v in E.values() if v not in pos)

def solve(s,seconds,assumptions=()):
    timer = Timer(max(.02,seconds),s.interrupt)
    timer.start()
    try:
        return s.solve_limited(assumptions=list(assumptions),expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def replay(C,proof,deadline):
    with Solver(name="m22",bootstrap_with=C) as chk:
        for i,line in enumerate(proof):
            if i%500==0 and monotonic()>deadline: return False
            if line.startswith("d"): continue
            c = list(map(int,line.split()))
            if c.pop()!=0: return False
            ok,_ = chk.propagate(assumptions=[-x for x in c])
            if ok: return False
            if not c: return True
            chk.add_clause(c)
    return False

# Measure sharp local density: peel first neighbor in each column, last
# in each remaining row, then repeat. A surviving edge would extend
# outwards four times to exactly AP6. The four passes remove at most
# (t-1)+(t-2)+(t-3)+(t-4) edges on t ordered vertices.
E12,C12,_ = instance(12,3)
samples = [seed12]
with Solver(name="g4",bootstrap_with=C12) as s:
    for it in range(140):
        s.set_phases([v if rng.randrange(2) else -v for v in E12.values()])
        if not s.solve(): break
        m = mask(s,E12)
        s.add_clause([v if m>>(v-1)&1 else -v for v in E12.values()])
        if m not in samples: samples.append(m)
from collections import Counter
assert all(audit(12,3,m)==(0,0) for m in samples)
print("distinct audited local masks; histogram of blue edge counts",
      len(samples),dict(Counter(66-m.bit_count() for m in samples)),flush=True)

E,C,top0 = instance(25,5)
def block_clauses(A,top):
    out = [[E[p] for p in combinations(T,2)] for T in combinations(A,3)]
    def bound(xs,b,lower):
        nonlocal top
        enc = (CardEnc.atleast if lower else CardEnc.atmost)(
            xs,bound=b,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        out.extend(enc.clauses)
    # Each red neighborhood is all blue, hence has at most five vertices.
    for i in A: bound([E[min(i,j),max(i,j)] for j in A if i!=j],6,True)
    bound([E[p] for p in combinations(A,2)],38,False)
    return out,top

layouts = [
    ("middle singleton",list(range(12)),list(range(13,25))),
    ("first singleton",list(range(1,13)),list(range(13,25))),
    ("last singleton",list(range(12)),list(range(12,24))),
    ("two exchanged seam vertices",list(range(10))+[13,14],[10,11]+list(range(15,25))),
    ("alternating blocks",list(range(0,24,2)),list(range(1,25,2))),
    ("nested blocks",list(range(6))+list(range(19,25)),list(range(6,18))),
]
model = None
for name,A,B in layouts:
    if monotonic()>start+213: break
    D,top = block_clauses(A,top0)
    D2,top = block_clauses(B,top)
    fixed_results = Counter()
    with Solver(name="g4",bootstrap_with=C+D+D2,with_proof=True) as s:
        for it in range(9):
            template = samples[0] if it==0 else rng.choice(samples)
            T = A if it%2==0 else B
            fixed = [(-1 if template>>(v-1)&1 else 1)*E[T[i],T[j]]
                     for (i,j),v in E12.items()]
            ans = solve(s,1.3,fixed)
            fixed_results[str(ans)] += 1
            if ans is True:
                model = mask(s,E)
                break
        if model is None:
            hint = [-v if seed25>>(v-1)&1 else v for v in E.values()]
            s.set_phases(hint)
            ans = solve(s,22)
            if ans is True: model = mask(s,E)
            print(name,"one fixed block",dict(fixed_results),"both blocks variable",ans,
                  "total conflicts",s.accum_stats()["conflicts"],flush=True)
        if model is not None: break

def unrestricted(n,hint,seconds):
    e,c,_ = instance(n,5)
    with Solver(name="g4",bootstrap_with=c,with_proof=True) as s:
        s.set_phases([-v if hint>>(v-1)&1 else v for v in e.values()])
        ans = solve(s,seconds)
        print("unrestricted central-edge encoding",n,"status",ans,
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is True: return mask(s,e)
        if ans is False:
            print("independent unrestricted RUP replay",
                  replay(c,s.get_proof(),start+288),flush=True)
    return None

if model is None:
    model = unrestricted(25,seed25,max(1,min(85,start+249-monotonic())))
if model is not None:
    counts = audit(25,5,model)
    print("25 CERTIFICATE",hex(model),counts,comb(25,5),comb(25,6),flush=True)
    assert counts==(0,0)
    red = {p for t,p in enumerate(combinations(range(25),2)) if model>>t&1}
    hint = sum(1<<t for t,p in enumerate(combinations(range(26),2)) if p in red or p[1]==25)
    m = unrestricted(26,hint,max(1,min(120,start+279-monotonic())))
    if m is not None:
        counts = audit(26,5,m)
        print("26 CERTIFICATE",hex(m),counts,comb(26,5),comb(26,6),flush=True)
        assert counts==(0,0)
```
