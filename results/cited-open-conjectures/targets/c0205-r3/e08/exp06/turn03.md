```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22

# Necessary slot bound, now including split-deletion witnesses:
# Splice any passing side to its own reverse, matching corresponding ports.
# Every crossing at a high port is then heavy. Its witness has the ENTIRE
# far interior on the far shore (delete the two other local tails/heads).
# Each internal witness has all but at most two far vertices on one shore.
# Lemma 2.1 therefore gives at most one assignment per high tail/head,
# excluding the crossing's slot. A far-on-W assignment has tail outside O:
# move O intersect U into the separator instead of deleting the matched far
# ports. This gives a witness with the entire far side on W. Reverse for
# far-on-U assignments. These conclusions require ALL heavy arcs to pass.
# a,b are the private low-out and low-in counts, t counts high-both;
# x=#O in the low-out class, y=#I in the low-in class.
# h >= max(a,b)+4*t-3+q+x+y and h <= s+t-6+x+y.
for s in (9,10,11):
    pp = [(a,b,s-a-b,q) for a in range(3,s) for b in range(a,s-a+1)
          for q in range(max(0,2-(s-a-b)), min(a,b)-2*(s-a-b)-3+1)]
    print("necessary profiles (up to reversal)",s,pp,flush=True)

# In the surviving profiles, q=2 must be a matching: deleting the root
# and a one-vertex cover of the matching would disconnect A from B.
# All free slots must be used. Encode the shore owned by each free slot
# just once, NOT a shore for every possible heavy arc. Impose connectivity
# by literal cuts, not an assumption that the generator produced a closure.
def problem(a,b,x,y):
    s=a+b
    A=range(a); B=range(a,s); V=range(s); Z=s; N=s+1
    C=[]; names={}; TRUE=1
    def var(key):
        if key not in names:
            names[key]=len(names)+2
        return names[key]
    def clause(*lits):
        if TRUE in lits: return
        st=set(lits); st.discard(-TRUE)
        if not any(-i in st for i in st): C.append(list(sorted(st)))
    def atmost(L,k):
        for J in combinations(L,k+1): clause(*[-v for v in J])
    def exactly(L,k):
        # Drop false constants before expanding.
        k-=L.count(TRUE); L=[v for v in L if abs(v)!=TRUE]
        if not 0<=k<=len(L): clause(); return
        atmost(L,k); atmost([-v for v in L],len(L)-k)
    E=[[(-TRUE if i==j else
         (TRUE if i<2 and j==a+i else -TRUE) if i<a and a<=j<s else
         var(("edge",i,j))) for j in range(N)] for i in range(N)]
    O=[E[v][Z] for v in V]; I=E[Z][:s]
    for v in A:
        exactly(E[v],3)
        if a==b: exactly([r[v] for r in E],4)
        else:
            L=[r[v] for r in E if r[v]!=-TRUE]
            atmost([-w for w in L],len(L)-4)
    for v in B:
        exactly([r[v] for r in E],3); exactly(E[v],4)
    for L,k in [(O[:a],x),(O[a:],3-x),(I[:a],3-y),(I[a:],y)]:
        exactly(L,k)
    clause(*O[2:a]); clause(*I[a+2:])
    # Simultaneously permute the two matched indices; permute the other
    # indices independently in A and B. Sort two-bit port colors.
    def sort_colors(u,v):
        clause(-O[v],O[u])
        for lit in (O[u],-O[u]):
            # Only compare the second bit if both first bits agree.
            f=1 if lit==O[u] else -1
            clause(-f*O[u],-f*O[v],-I[v],I[u])
    for u,v in [(0,1)]+[(u,u+1) for u in range(2,a-1)]+[(u,u+1) for u in range(a+2,s-1)]:
        sort_colors(u,v)

    P={(u,v):var(("tail-owns",u,v)) for u in B for v in A}
    Q={(u,v):var(("head-owns",u,v)) for u in B for v in A}
    for uv,p in P.items():
        u,v=uv; q=Q[uv]; e=E[u][v]
        clause(-e,p,q); clause(-p,e); clause(-q,e); clause(-p,-q)
    for u in B: exactly([O[u]]+[P[u,v] for v in A],1)
    for v in A: exactly([I[v]]+[Q[u,v] for u in B],1)

    H=[[var(("private shore",i,j)) for j in V] for i in V]
    T=[[var(("deleted",i,j)) for j in V] for i in V]
    for i in V:
        rev=i<a
        blocked=I[i] if rev else O[i]
        h=H[i]; t=T[i]
        clause(blocked,h[i]); atmost(t,2)
        for j in V:
            clause(-blocked,-h[j]); clause(-blocked,-t[j])
            clause(-h[j],-t[j]); clause(-h[j],-(I[j] if rev else O[j]))
        for u in V:
            for v in V:
                e=E[v][u] if rev else E[u][v]
                if e==-TRUE: continue
                own=(Q.get((v,u)) if rev else P.get((u,v))) if u==i else None
                arg=[-h[u],-e,h[v],t[v]]
                if own is not None:
                    arg.append(own); clause(-own,-h[v]); clause(-own,-t[v])
                clause(*arg)

    # Disjoint shores at common endpoints (including shores on opposite
    # sides of the ownership orientation).
    for u in B:
        for v,w in combinations(A,2):
            for j in V:
                clause(-Q[u,v],-Q[u,w],-H[v][j],-H[w][j])
        for v in A:
            for w in A:
                if w!=v:
                    for j in V: clause(-P[u,v],-Q[u,w],-H[w][j],H[u][j],T[u][j])
    for v in A:
        for u,w in combinations(B,2):
            for j in V:
                clause(-P[u,v],-P[w,v],-H[u][j],-H[w][j])
        for u in B:
            for w in B:
                if w!=u:
                    for j in V: clause(-Q[u,v],-P[w,v],-H[w][j],H[v][j],T[v][j])

    # The heavy incidence graph is a forest. With all slots used, the
    # endpoint owning an edge is its child, and blocked slots are roots.
    anc={(i,j):var(("ancestor",i,j)) for i in V for j in V if i!=j}
    for u in B:
        for v in A: clause(-P[u,v],anc[u,v]); clause(-Q[u,v],anc[v,u])
    for i,j in combinations(V,2): clause(-anc[i,j],-anc[j,i])
    for (i,j),l in anc.items():
        for k in V:
            if k!=i and k!=j: clause(-l,-anc[j,k],anc[i,k])

    # After exactly two deletions take the smaller shore and test both
    # directions. Smaller deletion sets follow by extending a bad cut.
    # Singletons are already covered by the degree constraints.
    for S in combinations(range(N),2):
        rem=[i for i in range(N) if i not in S]
        for k in range(2,len(rem)//2+1):
            for U in combinations(rem,k):
                W=[i for i in rem if i not in U]
                clause(*(E[i][j] for i in U for j in W))
                clause(*(E[j][i] for i in U for j in W))
    return C,E

for a,b in [(5,5),(5,6)]:
    for x in range(1,4):
        for y in range(x if a==b else 1,4):
            if x+y==6: continue  # h=s contradicts the forest bound
            st=monotonic()
            C,E=problem(a,b,x,y)
            with Minisat22(bootstrap_with=C) as sol:
                sol.conf_budget(14000 if a==b else 6500)
                ans=sol.solve_limited()
                print("slot SAT", (a,b,x,y), "clauses",len(C),"result",ans,
                      "conflicts",sol.accum_stats()["conflicts"],"sec",round(monotonic()-st,2),
                      flush=True)
                if ans:
                    m=set(sol.get_model())
                    rows=tuple(sum(1<<j for j,z in enumerate(r) if z==1 or (z!=-1 and z in m)) for r in E)
                    print("FULL-PASS CLOSURE rows including root last",rows,flush=True)
```
