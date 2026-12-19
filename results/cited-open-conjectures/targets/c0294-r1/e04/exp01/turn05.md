```python
from itertools import combinations, permutations, product, combinations_with_replacement
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# The checked cap-3 result gives 4*(N0+N1)+N2 >= 4 on each
# non-Hamiltonian selection. Classify the root by the HIGHEST contribution
# of any vertex, allowing a global arc reversal to make its outdegree <= 6.
start = monotonic()
def score(p):
    h = Counter()
    for omit in product(range(3), repeat=4):
        k = sum(x-(j<x) for x,j in zip(p,omit))
        h[min(k,8-k)] += 1
    return 4*(h[0]+h[1])+h[2]

profiles = [(score(p),p) for p in combinations_with_replacement(range(4),4)
            if 4 <= sum(p) <= 6]
print("all folded root profiles:",sorted(profiles,reverse=True),flush=True)
# Each vertex is included for 2 choices of the other member of its class.
# Therefore a counterexample needs 2*sum(scores) >= 4*243.
roots = [(s,p) for s,p in profiles if 2*15*s >= 4*243]
print("root cases not already excluded by incidence:",roots,flush=True)

E=[(u,v) for u in range(15) for v in range(u+1,15) if u//3 != v//3]
A={e:i for i,e in enumerate(E,1)}
A.update({(v,u):-i for (u,v),i in list(A.items())})
parts=[tuple(range(3*i,3*i+3)) for i in range(5)]
def build(p):
    nv=len(E); F=[]
    def fresh():
        nonlocal nv
        nv+=1
        return nv
    def sortbits(bits):
        row=[]
        for x in bits:
            for i,y in enumerate(row):
                hi,lo=fresh(),fresh()
                F.extend([[-x,hi],[-y,hi],[x,y,-hi],
                          [x,-lo],[y,-lo],[-x,-y,lo]])
                row[i],x=hi,lo
            row.append(x)
        return row
    for i,k in enumerate(p,1):
        for j in range(3):
            x=A[0,3*i+j]
            F.append([x if j<k else -x])
    scores={}
    for q in product(range(4),repeat=4):
        if 4 <= sum(q) <= 8:
            scores[q]=score(tuple(sorted(q)))
    high_flags=[]
    for u in range(15):
        V=[part for part in parts if u not in part]
        row=[A[u,v] for part in V for v in part]
        for t in combinations(row,9):
            F.extend([list(t),[-a for a in t]])
        counts=[sortbits([A[u,v] for v in part]) for part in V]
        high=fresh(); high_flags.append(high)
        for q,s in scores.items():
            guard=[]
            for row,k in zip(counts,q):
                if k: guard.append(-row[k-1])
                if k<3: guard.append(row[k])
            if s>score(p): F.append(guard)
            elif s < 33: F.append(guard+[-high])
    # At least this many vertices have score >= 33, even granting every
    # lower-score vertex the largest lower score actually available.
    smaller=max(s for s,_ in profiles if s<33)
    cap=score(p)
    high_min=(486-15*smaller+cap-smaller-1)//(cap-smaller)
    for t in combinations(high_flags,16-high_min):
        F.append(list(t))
    # Fix only relabelings preserving root arcs, via lex leaders.
    generators=[]
    for i in range(5):
        for a,b in combinations(range(3),2):
            if (i==0 and a==0) or (i and a<p[i-1]<=b): continue
            generators.append([(3*i+a,3*i+b)])
    for i,j in combinations(range(1,5),2):
        if p[i-1]==p[j-1]:
            generators.append([(3*i+k,3*j+k) for k in range(3)])
    for swaps in generators:
        perm=list(range(15))
        for a,b in swaps: perm[a],perm[b]=perm[b],perm[a]
        guard=[]
        for i,(u,v) in enumerate(E,1):
            y=A[perm[u],perm[v]]
            if i==y: continue
            F.append(guard+[i,-y])
            if i==-y: break
            eq=fresh()
            F.extend([guard+[i,y,eq],guard+[-i,-y,eq]])
            guard=[-eq]
    # Compact rooted-path relaxation of the full DP: split opposite
    # same-class endpoints, with a transversal of the other classes in each
    # half. UNSAT suffices; SAT must be checked by the unrestricted DP.
    for part in parts:
        trans=list(product(*(g for g in parts if g!=part)))
        paths={}
        for a,b in permutations(part,2):
            for t in trans:
                z=fresh(); paths[a,b,t]=z
                for seq in permutations(t):
                    w=(a,)+seq+(b,)
                    F.append([z]+[-A[x,y] for x,y in zip(w,w[1:])])
        for a,b in combinations(part,2):
            for t in trans:
                for w in product(*[tuple(x for x in g if x!=v)
                                   for g,v in zip([g for g in parts if g!=part],t)]):
                    F.append([-paths[a,b,t],-paths[b,a,w]])
    return F,nv,high_min

def count_model(m):
    pos=set(m); out=[0]*15
    for i,(u,v) in enumerate(E,1):
        if i not in pos: u,v=v,u
        out[u]|=1<<v
    counts=[]
    for pairs in product(*(combinations(g,2) for g in parts)):
        sel=sum(1<<v for pair in pairs for v in pair)
        base=pairs[0][0]; paths={(1<<base,base):1}
        for _ in range(9):
            nxt=Counter()
            for (mask,v),k in paths.items():
                rest=out[v]&sel&~mask
                while rest:
                    b=rest&-rest;rest-=b
                    nxt[mask|b,b.bit_length()-1]+=k
            paths=nxt
        counts.append(sum(k for (_,v),k in paths.items() if out[v]>>base&1))
    print("degrees",[x.bit_count() for x in out],"positive selections",
          sum(x>0 for x in counts),"/",len(counts),"cycles",sum(counts),
          "bits","".join(str(int(i in pos)) for i in range(1,91)),flush=True)

for sc,p in sorted(roots):
    F,nv,need=build(p)
    print("root",p,"score",sc,"high vertices needed",need,"vars/clauses",nv,len(F),flush=True)
    with Solver(name="g4",bootstrap_with=F,with_proof=True) as s:
        s.conf_budget(180000)
        ans=s.solve_limited()
        print("answer",ans,"conflicts",s.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            count_model(s.get_model())
        elif ans is False:
            with Solver(name="m22",bootstrap_with=F) as ck:
                n=0
                for line in s.get_proof()+["0"]:
                    w=line.split()
                    if w[0]=="d": continue
                    assert w[-1]=="0"
                    c=list(map(int,w[:-1]))
                    ok,_=ck.propagate(assumptions=[-a for a in c])
                    assert not ok
                    n+=1
                    if not c: break
                    ck.add_clause(c)
                print("independently checked RUP additions through empty",n,flush=True)
    if monotonic()-start>175: break
```
