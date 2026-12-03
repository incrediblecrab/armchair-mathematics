```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Solver

# Derive a pruning constraint on *each* of the 243 selections of a 3-core.
# Test exactly how many min-semidegree-2 vertices a non-Hamiltonian
# selection needs if it has no vertex of smaller semidegree.
E = [(u,v) for u in range(10) for v in range(u+1,10) if u//2 != v//2]
A = {e:i for i,e in enumerate(E,1)}
A.update({(v,u):-i for (u,v),i in list(A.items())})

def build(p, cap):
    F=[]; nv=40
    def fresh():
        nonlocal nv
        nv+=1
        return nv
    for i,k in enumerate(p,1):
        for j in range(2):
            x=A[0,2*i+j]
            F.append([x if j<k else -x])
    flags=[]
    for u in range(10):
        row=[A[u,v] for v in range(10) if (u,v) in A]
        z=fresh(); flags.append(z)
        for t in combinations(row,7):
            F.extend([list(t),[-a for a in t]])
        for t in combinations(row,6):
            F.extend([[z,*t],[z,*(-a for a in t)]])
    for t in combinations(flags,cap+1):
        F.append([-a for a in t])
    # Lex-max among relabelings preserving root and its entire arc profile.
    generators=[]
    for i in range(1,5):
        if p[i-1]!=1: generators.append([(2*i,2*i+1)])
    for i,j in combinations(range(1,5),2):
        if p[i-1]==p[j-1]:
            generators.append([(2*i,2*j),(2*i+1,2*j+1)])
    for swaps in generators:
        perm=list(range(10))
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
    # D[M,v]: Hamilton path from 0 to v on {0} union M.
    D={}
    for m in range(1,512):
        S=[v for v in range(1,10) if m&(1<<(v-1))]
        for v in S:
            if len(S)==1:
                if (0,v) in A: D[m,v]=A[0,v]
                continue
            t=m^(1<<(v-1))
            pred=[(D[t,u],A[u,v]) for u in S if (t,u) in D and (u,v) in A]
            if pred:
                z=fresh(); D[m,v]=z
                F.extend([[-x,-y,z] for x,y in pred])
    for v in range(2,10):
        F.append([-D[511,v],-A[v,0]])
    return F

def check_rup(F,proof):
    # No solving, learning or preprocessing in the checking backend.
    # Ignoring deletions is sound for RUP. Also explicitly check the empty
    # clause, including when a proof logger omits its final line.
    n=0
    with Solver(name="m22",bootstrap_with=F) as ck:
        for line in list(proof)+["0"]:
            s=line.split()
            if s[0]=="d": continue
            assert s[-1]=="0"
            c=list(map(int,s[:-1]))
            ok,_=ck.propagate(assumptions=[-a for a in c])
            if ok: return False,n,c[:12]
            n+=1
            if not c: return True,n,[]
            ck.add_clause(c)
    raise AssertionError

def verify_model(m):
    pos=set(m); out=[0]*10
    for i,(u,v) in enumerate(E,1):
        if i not in pos: u,v=v,u
        out[u]|=1<<v
    paths={(1,0):1}
    for _ in range(9):
        nxt=Counter()
        for (mask,v),k in paths.items():
            rest=out[v]&~mask
            while rest:
                b=rest&-rest; rest-=b
                nxt[mask|b,b.bit_length()-1]+=k
        paths=nxt
    count=sum(k for (mask,v),k in paths.items() if out[v]&1)
    return "".join(str(int(i in pos)) for i in range(1,41)),[a.bit_count() for a in out],count

start=monotonic()
for cap in (2,1,3):
    all_checked=True
    for p in [(2,0,0,0),(1,1,0,0)]:
        F=build(p,cap)
        with Solver(name="g4",bootstrap_with=F,with_proof=True) as s:
            s.conf_budget(180000)
            ans=s.solve_limited()
            print("cap/profile",cap,p,"clauses",len(F),"answer",ans,
                  "conflicts",s.accum_stats()["conflicts"],flush=True)
            if ans is True:
                print("bits, degrees, Hamilton count",verify_model(s.get_model()),flush=True)
                all_checked=False
                break
            if ans is None:
                all_checked=False
                break
            checked=check_rup(F,s.get_proof())
            print("independent RUP check",checked,"elapsed",round(monotonic()-start,2),flush=True)
            all_checked &= checked[0]
    if cap==2 and all_checked:
        print("certified: every nonham selection satisfies 3*(N0+N1)+N2 >= 3",flush=True)
    if monotonic()-start>175: break

# Exact penalty-incidence bounds, conditional on including the vertex.
# A value below 3 selections' worth is sufficient if cap=2 was excluded.
for r,ds in [(3,range(4,7)),(4,range(6,9)),(5,[10])]:
    den=comb(r,2)**4
    for d in ds:
        rows=[]
        for p in combinations_with_replacement(range(r+1),4):
            if sum(p)!=d: continue
            hist=[0]*5
            for ks in product(range(3),repeat=4):
                mult=1
                for a,k in zip(p,ks):
                    if k>a or 2-k>r-a: mult=0; break
                    mult*=comb(a,k)*comb(r-a,2-k)
                h=sum(ks);hist[min(h,8-h)]+=mult
            assert sum(hist)==den
            score=3*(hist[0]+hist[1])+hist[2]
            rows.append((score,p,hist))
        score,p,h=max(rows)
        print("r,d",r,d,"worst profile",p,"folded histogram",h,
              "max mean 10-vertex penalty",f"{10*score}/{den}",
              "vs threshold 3",flush=True)
```
