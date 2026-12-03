```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
from time import monotonic
from threading import Timer
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
V = range(25)
pairs = list(combinations(V,2))
P = {p:t+1 for t,p in enumerate(pairs)}
perms = list(permutations(range(4)))

# In the minimum-blue-degree >=7 case, e_blue<=90 leaves at most
# five vertices of degree >7. Among the >=20 degree-seven vertices
# the certified 19-vertex bound gives four pairwise red anchors.
# Every other vertex meets a nonempty subset of anchors in blue.
# Private neighbors of each anchor form a blue clique (else red K5);
# with their anchor there are at most five vertices. The seven excess
# incidences 4*7-(25-4) determine a small exhaustive list of skeletons.
types = [t for t in range(1,16) if t.bit_count()>=2]
def orbit(T):
    return min(tuple(sorted(sum(1<<p[i] for i in range(4) if t>>i&1)
                            for t in T)) for p in perms)
patterns = set()
def gen(T,lo,excess):
    if not excess:
        sizes = [7-sum(t>>i&1 for t in T) for i in range(4)]
        if all(0<=a<=4 for a in sizes) and sum(sizes)+len(T)==21:
            patterns.add(orbit(T))
        return
    for j in range(lo,len(types)):
        t = types[j]
        if t.bit_count()-1<=excess:
            gen(T+(t,),j,excess-t.bit_count()+1)
gen((),0,7)
print("canonical four-anchor skeletons",len(patterns),
      "by number of shared vertices",dict(Counter(map(len,patterns))),flush=True)

def skeleton(T):
    A = [7-sum(t>>i&1 for t in T) for i in range(4)]
    typ = [0]*4+[1<<i for i in range(4) for _ in range(A[i])]+list(T)
    assert len(typ)==25
    fixed = {}
    groups = [[i]+[j for j in range(4,25) if typ[j]==1<<i] for i in range(4)]
    for i,j in pairs:
        if i<4:
            fixed[i,j] = bool(typ[j]>>i&1)
        elif typ[i]==typ[j] and typ[i].bit_count()==1:
            fixed[i,j] = True
    # Red common neighborhoods of two anchors have no red triangle.
    # Those of one anchor have no red K4. Check vertex bounds before SAT.
    subsets = []
    for z in range(1,15):
        H = [i for i in V if (i>=4 or not (z>>i&1)) and typ[i]&z==0]
        if len(H)>{1:18,2:12,3:5}[z.bit_count()]:
            return None
        subsets.append((len(H),H))
    return fixed,groups,subsets

cases = [(T,skeleton(T)) for T in sorted(patterns)]
cases = [(T,sk) for T,sk in cases if sk is not None]
print("survive anchor common-red-neighborhood orders",len(cases),flush=True)

def make(sk):
    fixed,groups,subsets = sk
    top = 300
    C = []
    def card(xs,k,lower=False):
        nonlocal top
        if lower and k<=0 or not lower and k>=len(xs): return
        if lower and k>len(xs) or not lower and k<0:
            C.append([])
            return
        enc = (CardEnc.atleast if lower else CardEnc.atmost)(
            xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        C.extend(enc.clauses)
    slack = []
    for i in range(4,25):
        inc = [(min(i,j),max(i,j)) for j in V if j!=i]
        b = sum(fixed.get(p,False) for p in inc)
        xs = [P[p] for p in inc if p not in fixed]
        card(xs,7-b,True)
        extra = list(range(top+1,top+6))
        top+=5
        slack.extend(extra)
        C.extend([-v,u] for u,v in zip(extra,extra[1:]))
        card(xs+[-v for v in extra],12-b)
    card(slack,5)
    for h,H in subsets:
        if h<6: continue
        es = list(combinations(H,2))
        xs = [P[p] for p in es if p not in fixed]
        b = sum(fixed.get(p,False) for p in es)
        card(xs,4*h-10-b)
        if h>=10 and all(not any(i in H for i in g[:1]) for g in []):
            # For a two-anchor common red neighborhood, every local red
            # neighborhood is a blue clique of size at most five.
            if len(set(range(4))-set(H))==2:
                for i in H:
                    ps = [(min(i,j),max(i,j)) for j in H if i!=j]
                    card([P[p] for p in ps if p not in fixed],
                         h-6-sum(fixed.get(p,False) for p in ps),True)
    # Generate only fixed-color-compatible extensions into a forbidden clique.
    for size,red in ((5,True),(6,False)):
        def visit(used,left,lits):
            if len(used)==size:
                C.append(lits)
                return
            for k,j in enumerate(left):
                if len(left)-k < size-len(used): break
                ps = [(i,j) for i in used]
                nl = lits+[P[p] if red else -P[p] for p in ps if p not in fixed]
                nex = [v for v in left[k+1:] if fixed.get((j,v)) is None or fixed[j,v]!=red]
                visit(used+[j],nex,nl)
        visit([],list(V),[])
    return C

def timed(s,secs):
    timer = Timer(max(.03,secs),s.interrupt)
    timer.start()
    try: return s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def counts(n,red):
    return (sum(all(p in red for p in combinations(A,2)) for A in combinations(range(n),5)),
            sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                for a,b,c,d,e,f in combinations(range(n),6)))

def try_order(B,seconds):
    # The input graph has unrestricted vertex order. Generate all
    # oriented simple blue paths of length five; each specifies precisely
    # one forbidden relative order, not all orders of its six vertices.
    adj = [set() for _ in V]
    for i,j in B:
        adj[i].add(j)
        adj[j].add(i)
    def lt(i,j):
        return P[i,j] if i<j else -P[j,i]
    C = []
    for a,b,c in combinations(V,3):
        x,y,z = P[a,b],P[b,c],P[a,c]
        C.extend(([-x,-y,z],[x,y,-z]))
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        end = monotonic()+seconds
        cuts = 0
        while monotonic()<end:
            ans = timed(s,end-monotonic())
            if ans is not True: return str(ans),cuts,None
            pos = set(s.get_model())
            order = sorted(V,key=lambda v:sum(lt(w,v) in pos for w in V if w!=v))
            r = {v:i for i,v in enumerate(order)}
            batch = []
            for f in V:
                L = sorted((v for v in adj[f] if r[v]<r[f]),key=r.__getitem__)
                for ii,b in enumerate(L[1:],1):
                    for e in adj[b]:
                        if not r[b]<r[e]<r[f]: continue
                        for c in adj[e]:
                            if not r[b]<r[c]<r[e]: continue
                            for d in adj[c]:
                                if r[c]<r[d]<r[e]:
                                    for a in L[:ii]:
                                        batch.append([-lt(a,b),-lt(b,c),-lt(c,d),-lt(d,e),-lt(e,f)])
            if not batch:
                red = {(i,j) for i,j in pairs if tuple(sorted((order[i],order[j]))) not in B}
                assert counts(25,red)==(0,0)
                return "SAT",cuts,sum(1<<t for t,p in enumerate(pairs) if p in red)
            cuts+=len(batch)
            s.append_formula(batch)
    return "budget",cuts,None

stats = Counter()
model = None
for T,sk in cases:
    if monotonic()-start>228: break
    C = make(sk)
    fixed = sk[0]
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        for iteration in range(3):
            ans = timed(s,3.0 if iteration==0 else .7)
            if iteration==0: stats["skeleton SAT status "+str(ans)]+=1
            if ans is not True: break
            pos = set(s.get_model())
            B = {p for p in pairs if fixed.get(p,P[p] in pos)}
            assert all(sum(i in p for p in B)>=7 for i in V) and len(B)<=90
            # A blue K6 is impossible in any order.
            assert not any(all(p in B for p in combinations(A,2)) for A in combinations(V,6))
            s.add_clause([-P[p] if p in B else P[p] for p in pairs if p not in fixed])
            result,cuts,model = try_order(B,1.8 if iteration==0 else .65)
            stats["order "+result]+=1
            if model is not None:
                print("AUDITED 25",hex(model),"0 /",comb(25,5),"and 0 /",comb(25,6),flush=True)
                break
    if model is not None: break
print("minimum-degree-seven search",dict(stats),"seconds",round(monotonic()-start,1),flush=True)

if model is not None:
    n = 26
    E = {p:t for t,p in enumerate(combinations(range(n),2),1)}
    C = [[E[p] for p in combinations(A,2)] for A in combinations(range(n),5)]
    C.extend([-E[p] for p in ((a,f),(b,f),(b,e),(c,e),(c,d))]
             for a,b,c,d,e,f in combinations(range(n),6))
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.set_phases([-v if j==25 or model>>(P[i,j]-1)&1 else v for (i,j),v in E.items()])
        ans = timed(s,max(1,min(100,start+280-monotonic())))
        print("unrestricted 26",ans,flush=True)
        if ans is True:
            pos = set(s.get_model())
            red = {p for p,v in E.items() if v not in pos}
            assert counts(26,red)==(0,0)
            print("AUDITED 26",hex(sum(1<<(E[p]-1) for p in red)),
                  "0 /",comb(26,5),"and 0 /",comb(26,6),flush=True)
```
