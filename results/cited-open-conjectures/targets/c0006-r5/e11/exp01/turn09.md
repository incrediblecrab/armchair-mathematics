```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic
from pathlib import Path
import tempfile, hashlib, gzip, random
from pysat.solvers import Glucose4, Minisat22
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Treat the two end splits exhaustively over placements, not just over
# random samples. A red path with six vertices inside one side of the
# red neighbourhood of q would close through q, so that neighbourhood
# admits five ordered path-height classes, each a blue clique of size <=6.
# Encode these redundant bounds on dense, forced red neighbourhoods.
start=monotonic()
root=Path(tempfile.mkdtemp(prefix="mc7-endcert-",dir="."))
rng=random.Random(92039)
def comps(s,k):
    if k==1:
        yield (s,)
    else:
        for i in range(s+1):
            for h in comps(s-i,k-1): yield (i,)+h

def make(g):
    n=6+sum(g)
    q=tuple(i+sum(g[:i+1]) for i in range(6))
    Q=set(q); c=q[3]; V=range(n)
    out=sorted(set(V)-Q)
    pool=IDPool()
    E={ij:pool.id() for ij in combinations(V,2)}
    C=[]; fixed={}
    def setcol(v,color):
        if fixed.get(v)!=color:
            C.append([v if color else -v])
            if v not in fixed: fixed[v]=color
    for (i,j),v in E.items():
        if not ((i<c and i not in Q) or (j>c and j not in Q)):
            setcol(v,False)
    # Insert AP clauses with 1, 2, or 3 outsiders, using earlier units to
    # simplify. Preserve contradictions even if opposite units are found.
    short=set()
    for k in (1,2,3):
        qss=list(combinations(q,7-k))
        for xs in combinations(out,k):
            for qs in qss:
                a,b,h,d,e,f,z=sorted(xs+qs)
                row=(E[a,z],E[b,z],E[b,f],E[h,f],E[h,e],E[d,e])
                if any(fixed.get(v) is True for v in row): continue
                cl=tuple(sorted(v for v in row if v not in fixed))
                if not cl: C.append([])
                elif len(cl)==1: setcol(cl[0],True)
                elif len(cl)<=4: short.add(cl)
    C.extend(map(list,sorted(short,key=lambda t:(len(t),t))))
    # Simplify the exact path reachability encoding using known colours.
    # None denotes an impossible state, not an unconstrained SAT variable.
    A={}
    for s in range(2,7):
        for d in range(s-1,n):
            for i in range(n-d):
                j=i+d; e=E[i,j]
                prev=A.get((s,i+1,j) if s%2==0 else (s,i,j-1))
                sub=A.get((s-1,i,j-1) if s%2==0 else (s-1,i+1,j))
                if fixed.get(e) is True or (s>2 and sub is None):
                    if prev is not None: A[s,i,j]=prev
                    continue
                if s==2 and prev is None:
                    A[s,i,j]=-e
                    continue
                u=A[s,i,j]=pool.id()
                if prev is not None: C.append([-prev,u])
                C.append([e,u] if s==2 else [e,-sub,u])
    for (i,j),e in E.items():
        u=A.get((6,i+1,j))
        if u is not None: C.append([e,-u])
    P={ij:v for ij,v in E.items() if fixed.get(v) is not False}
    for t in (2,3):
        T={}
        for i,j in E:
            hs=[h for h in range(i+t-1,j) if (i,h) in P and fixed.get(E[h,j]) is not False]
            if not hs: continue
            u=T[i,j]=pool.id()
            for h in hs: C.append([-P[i,h],-E[h,j],u])
        P=T
    for (i,j),e in E.items():
        if fixed.get(e) is False: continue
        for h in range(i+3,j-2):
            if (i,h) in P and (h,j) in P: C.append([-P[i,h],-P[h,j],-e])
    # Known neighbours alone suffice for this strengthening. Use a single
    # copy per distinct set; small sets do not need a cardinality encoding.
    groups=set()
    for z in q:
        for side in ([i for i in out if i<z],[i for i in out if i>z]):
            ns=tuple(i for i in side if fixed.get(E[min(i,z),max(i,z)]) is True)
            if len(ns)>=16: groups.add(ns)
    for ns in sorted(groups):
        if len(ns)>30:
            # Do NOT assert the pigeonhole conclusion as an axiom.
            # The rank and blue-class size clauses below prove it as well.
            pass
        D={i:[pool.id() for _ in range(5)] for i in ns}
        for i in ns:
            C.append(D[i])
            C.extend([-x,-y] for x,y in combinations(D[i],2))
        for i,j in combinations(ns,2):
            e=E[i,j]
            for a in range(5):
                for b in range(a+1): C.append([-D[i][a],-D[j][b],-e])
        for h in range(5):
            C.extend(CardEnc.atmost([D[i][h] for i in ns],bound=6,
                     vpool=pool,encoding=EncType.seqcounter).clauses)
    return n,q,E,C

def direct(n,red):
    R=[bytearray(n) for _ in range(n)]
    for i,j in red: R[i][j]=1
    mc=ap=0
    for a,b,c,d,e,f,g in combinations(range(n),7):
        mc+=bool(R[a][b] and R[b][c] and R[c][d] and R[d][e] and R[e][f] and R[f][g] and R[a][g])
        ap+=not(R[a][g] or R[b][g] or R[b][f] or R[c][f] or R[c][e] or R[d][e])
    return mc,ap

def certificate(C,proof,g):
    rows=[]
    with Minisat22(bootstrap_with=C) as ck:
        for line in list(proof)+["0"]:
            if not line or line.startswith("d"): continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            assert not ck.propagate(assumptions=[-u for u in row])[0],(g,len(rows))
            rows.append(row)
            if not row: break
            ck.add_clause(row)
    assert rows[-1]==[]
    name="_".join(map(str,g)); h=hashlib.sha256()
    for ext,ls,head in [("cnf",C,f"p cnf {max(abs(x) for cl in C for x in cl)} {len(C)}\n"),
                        ("rup",rows,"")]:
        data=(head+"".join(" ".join(map(str,cl+[0]))+"\n" for cl in ls)).encode()
        with gzip.open(root/(name+"."+ext+".gz"),"wb",compresslevel=1) as f: f.write(data)
        h.update(data)
    return len(rows),h.hexdigest()[:16]

def dominates(g,u): return all(x>=y for x,y in zip(g,u))
U=[]; S=[]; tested=set(); manifest=[]
def run(g,budget):
    if any(dominates(g,u) for u in U): return "u"
    if any(dominates(s,g) for s in S): return "s"
    if (g,budget) in tested: return "?"
    tested.add((g,budget))
    n,q,E,C=make(g)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        if ans is None: return "?"
        if not ans:
            steps,sha=certificate(C,sol.get_proof(),g)
            manifest.append((g,steps,sha))
            U[:]=[u for u in U if not dominates(u,g)]+[g]
            return "U"
        pos={x for x in sol.get_model() if x>0}
    red={ij for ij,e in E.items() if e in pos}
    assert all((i<q[3] and i not in q) or (j>q[3] and j not in q) for i,j in red)
    assert direct(n,red)==(0,0)
    S[:]=[s for s in S if not dominates(g,s)]+[g]
    if n==39:
        print("COUNTEREXAMPLE Q",[i+1 for i in q],"red",sorted((i+1,j+1) for i,j in red),
              "seven-subsets",comb(n,7),"counts",0,0,flush=True)
        raise SystemExit
    return "S"

# A fixed prefix before q1 is wholly red to q6: the unique AP on
# Q+x has first edge xq6 and all remaining edges inside Q. With 31
# such vertices the five blue height classes give an explicit symbolic
# pigeonhole certificate without running a hard five-bin SAT proof.
analytic=(31,0,0,0,0,0,0)
U.append(analytic)
targets={4:[(0,0,0,0)+h for h in comps(33,3)],
         37:[h+(0,0,0) for h in comps(33,4)]}
for vs in targets.values(): rng.shuffle(vs)

# Reusable obstructions: trim a representative selected from the current
# uncovered points. Try reductions before tackling the full support.
def shrink(g,budget,deadline):
    h=list(g)
    order=sorted(range(7),key=lambda j:-h[j])
    for j in order:
        if not h[j] or monotonic()>deadline: continue
        lo=-1; hi=h[j]
        while hi-lo>1 and monotonic()<deadline:
            m=(lo+hi)//2
            cand=tuple(h[:j]+[m]+h[j+1:])
            ans=run(cand,budget)
            if ans in "Uu": hi=m
            else: lo=m
        h[j]=hi

for c,seconds in [(4,105),(37,145)]:
    until=monotonic()+seconds
    vs=targets[c]
    fresh=Counter()
    for g in vs:
        if monotonic()>until or monotonic()-start>258: break
        if any(dominates(g,u) for u in U): continue
        # A smaller SAT model is only used to skip weaker subinstances.
        # Increasing the budget on the full point is a separate exact test.
        found=None
        for drop,budget in [(8,2200),(4,3600),(0,10000)]:
            v=list(g)
            for _ in range(drop):
                ids=[i for i,x in enumerate(v) if x]
                j=rng.choice(ids); v[j]-=1
            v=tuple(v)
            ans=run(v,budget)
            fresh[ans]+=1
            if ans in "Uu":
                found=v; break
            if monotonic()>until: break
        if found: shrink(found,1600,until)
    left=[g for g in vs if not any(dominates(g,u) for u in U)]
    print("q4",c,"placements",len(vs),"excluded",len(vs)-len(left),
          "remaining",len(left),"new tests",dict(fresh),
          "examples unresolved",left[:6],flush=True)

# The cores also apply to interior q4 splits, by deletion in all gaps.
@lru_cache(None)
def survivors(i,left,us):
    if not us: return comb(left+6-i,6-i)
    if any(not any(u[i:]) for u in us): return 0
    if i==6: return int(not any(u[i]<=left for u in us))
    return sum(survivors(i+1,left-v,tuple(u for u in us if u[i]<=v)) for v in range(left+1))
left=survivors(0,33,tuple(sorted(U)))
print("all placements excluded by THIS run alone",comb(39,6)-left,"remaining",left,
      "antichain",sorted(U),flush=True)
print("checked refutations",len(manifest),"frontier proof identifiers",
      [(g,s,h) for g,s,h in manifest if g in U],"seconds",round(monotonic()-start,1),flush=True)
```
