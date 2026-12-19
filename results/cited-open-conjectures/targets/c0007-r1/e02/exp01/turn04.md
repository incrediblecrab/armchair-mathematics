```python
from itertools import combinations
from math import comb
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800", 16)

# H3(i,j), H5(i,j): a reverse inward traversal starting at j exists
# in [i,j], with respectively 3 or 5 vertices. Prepend i to the suffix.
# A new R3 ending at its largest vertex j uses j,i,h for some h<j.
# A new R5 uses j,i,h,c,d, where h was already an R3 endpoint.
# A new AP6 uses i,j,b,e,c,d, where j was already an R5 endpoint.
def audit_marks(n, mask):
    B = {p for t,p in enumerate(combinations(range(n),2)) if not (mask >> t & 1)}
    h3,h5 = set(),set()
    for i in reversed(range(n)):
        N = sorted(j for j in range(i+1,n) if (i,j) in B)
        old3 = h3.copy()
        h3.update(N[1:])
        h5.update(j for j in N if any(h<j and h in old3 for h in N))
        direct3 = {c for a,b,c in combinations(range(i,n),3) if (a,c) in B and (a,b) in B}
        direct5 = {e for a,b,c,d,e in combinations(range(i,n),5)
                   if all(p in B for p in ((a,e),(a,d),(b,d),(b,c)))}
        assert h3==direct3 and h5==direct5
audit_marks(25,seed)

def instance(n,k,ub):
    E = {p:v for v,p in enumerate(combinations(range(n),2),1)}
    C = [[E[p] for p in combinations(A,2)] for A in combinations(range(n),k)]
    const = len(E)+1
    C.append([const])
    top = const
    def gate(is_and,*args):
        nonlocal top
        identity = const if is_and else -const
        if -identity in args:
            return -identity
        xs = tuple(dict.fromkeys(x for x in args if x!=identity))
        if not xs: return identity
        if len(xs)==1: return xs[0]
        top += 1
        z = top
        if is_and:
            C.extend([-z,x] for x in xs)
            C.append([z,*(-x for x in xs)])
        else:
            C.extend([z,-x] for x in xs)
            C.append([-z,*xs])
        return z

    H3,H5 = [-const]*n,[-const]*n
    cuts = {}
    for i in reversed(range(n)):
        earlier,earlier3 = -const,-const
        for j in range(i+1,n):
            x = E[i,j]
            h = H3[j]
            if H5[j]!=-const:
                C.append([-x,-H5[j]])
            H5[j] = gate(False,H5[j],gate(True,x,earlier3))
            H3[j] = gate(False,h,gate(True,x,earlier))
            earlier3 = gate(False,earlier3,gate(True,x,h))
            earlier = gate(False,earlier,x)
        # All edges from the i-vertex prefix to H5(i,*) must be red.
        # If the prefix must contain a red K_t, H5 cannot have a red K_(k-t).
        for t,r in ub.items():
            if t>=k or r!=i: continue
            eligible = [j for j in range(i,n) if H5[j]!=-const]
            count = 0
            for A in combinations(eligible,k-t):
                C.append([-H5[j] for j in A]+[E[p] for p in combinations(A,2)])
                count += 1
            cuts[t] = count
    if k-1 in ub and n>ub[k-1]:
        # A red neighborhood avoids both red K_(k-1) and blue AP6.
        for i in range(n):
            xs = [E[min(i,j),max(i,j)] for j in range(n) if i!=j]
            enc = CardEnc.atleast(xs,bound=n-ub[k-1],top_id=top,encoding=EncType.seqcounter)
            top = enc.nv
            C.extend(enc.clauses)
    return E,C,top,cuts

def audit(n,k,mask):
    B = {p for t,p in enumerate(combinations(range(n),2)) if not (mask >> t & 1)}
    K = sum(all(p not in B for p in combinations(A,2)) for A in combinations(range(n),k))
    P = sum(all(p in B for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in combinations(range(n),6))
    print("DIRECT",n,k,hex(mask),K,"/",comb(n,k),P,"/",comb(n,6),flush=True)
    assert K==P==0

def replay(C,proof,deadline):
    # A RUP-only acceptance criterion; a RAT-only step yields no certificate.
    with Solver(name="m22",bootstrap_with=C) as S:
        for i,line in enumerate(proof):
            if i%1000==0 and monotonic()>deadline:
                return False,("replay deadline",i)
            if line.startswith("d"): continue
            cl = list(map(int,line.split()))
            if not cl or cl[-1]!=0: return False,("invalid record",i)
            cl.pop()
            ok,_ = S.propagate(assumptions=[-x for x in cl])
            if ok: return False,("not verified RUP",i,cl[:10])
            if not cl: return True,("verified empty clause",i+1)
            S.add_clause(cl)
    return False,("missing empty clause",len(proof))

def run(n,k,ub,seconds,hint=None):
    E,C,nv,cuts = instance(n,k,ub)
    print("INSTANCE n,k",n,k,"vars",nv,"clauses",len(C),"suffix cuts by t",cuts,
          "using upper bounds",ub,flush=True)
    t0 = monotonic()
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as S:
        if hint is not None:
            S.set_phases([-v if hint>>(v-1)&1 else v for v in E.values()])
        timer = Timer(max(.05,min(seconds,start+262-monotonic())),S.interrupt)
        timer.start()
        try:
            ans = S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("STATUS",n,k,ans,"conflicts",S.accum_stats()["conflicts"],
              "seconds",round(monotonic()-t0,2),flush=True)
        if ans is True:
            pos = set(S.get_model())
            mask = sum(1<<(v-1) for v in E.values() if v not in pos)
            audit(n,k,mask)
            return "SAT",mask
        if ans is False:
            proof = S.get_proof()
            ok,details = replay(C,proof,min(start+288,monotonic()+45))
            print("PROOF",n,k,"records",len(proof),details,flush=True)
            return ("CHECKED" if ok else "UNCHECKED"),None
    return "UNKNOWN",None

# K1 is automatic; with no red K2 the whole graph is blue.
ub = {1:1,2:6}
for n,k,budget in [(13,3,16),(19,4,72)]:
    status,_ = run(n,k,ub,budget)
    if status=="CHECKED":
        ub[k]=n
status,model = run(25,5,ub,145,seed)
if status=="CHECKED":
    m12 = int("55295ebbc1a0570",16)
    red12 = {p for t,p in enumerate(combinations(range(12),2)) if m12>>t&1}
    m24 = sum(1<<t for t,(i,j) in enumerate(combinations(range(24),2))
              if i//12!=j//12 or (i%12,j%12) in red12)
    audit(24,5,m24)
elif status=="SAT":
    oldred = {p for t,p in enumerate(combinations(range(25),2)) if model>>t&1}
    hint = sum(1<<t for t,p in enumerate(combinations(range(26),2)) if p in oldred or p[1]==25)
    run(26,5,ub,max(1,start+260-monotonic()),hint)
```
