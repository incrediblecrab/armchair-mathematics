```python
from itertools import combinations, product
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

# Close the gap between the optimistic upper bound of one critical arc
# on the 8-side and the observed value zero. Encode the entire 8+10
# splice, including both unknown port bijections, in every instance.
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

def mask(xs):
    return sum(1 << x for x in xs)

def transpose(rows):
    return tuple(mask(i for i,r in enumerate(rows) if r >> j & 1)
                 for j in range(len(rows)))

def reach(rows, start, live):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

N = 18
V = range(N)
full = (1 << N)-1
deletions = [mask(S) for k in range(3) for S in combinations(V,k)]
parts = [(list(range(4)),list(range(4,8))),
         (list(range(8,13)),list(range(13,18)))]

def build(x,y):
    F = [[1]]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*ls):
        if 1 not in ls:
            F.append([z for z in ls if z != -1])
    def atmost(L,k):
        k -= L.count(1)
        L = [z for z in L if abs(z)!=1]
        if k<0:
            add()
        else:
            for J in combinations(L,k+1):
                add(*[-z for z in J])
    def exact(L,k):
        atmost(L,k)
        atmost([-z for z in L],len(L)-k)

    E = [[-1]*N for u in V]
    O, I = [-1]*N, [-1]*N
    for A,B in parts:
        for i,u in enumerate(A):
            I[u] = var()
            if i<3:
                E[u][B[i]]=1
        for u in B:
            O[u]=var()
        for tails,heads in [(A,A),(B,B),(B,A)]:
            for u,v in product(tails,heads):
                if u!=v:
                    E[u][v]=var()
        exact([I[v] for v in A],3)
        exact([O[u] for u in B],3)
        for u in A+B:
            exact([E[u][v] for v in A+B]+[O[u]],3 if u in A else 4)
            exact([E[v][u] for v in A+B]+[I[u]],4 if u in A else 3)
    for i,(_,B) in enumerate(parts):
        A=parts[1-i][0]
        for u,v in product(B,A):
            E[u][v]=var()
        for u in B:
            exact([E[u][v] for v in A]+[-O[u]],1)
        for v in A:
            exact([E[u][v] for u in B]+[-I[v]],1)

    # Every genuinely strong assembly passes these local necessary cuts.
    for A,B in parts:
        local=A+B
        for S in combinations(local,2):
            rem=[u for u in local if u not in S]
            for k in range(1,len(rem)):
                for U in combinations(rem,k):
                    W=[v for v in rem if v not in U]
                    add(*(O[u] for u in U),*(E[u][v] for u in U for v in W))
                    add(*(I[u] for u in U),*(E[v][u] for u in U for v in W))

    # Full global certificate for the selected arc. No restriction on
    # what the two far shores or their entry-to-exit reachability look like.
    U,S,W=[[var() for v in V] for _ in range(3)]
    for v in V:
        exact([U[v],S[v],W[v]],1)
    exact(S,2)
    add(U[x]); add(W[y]); add(E[x][y])
    for u,v in product(V,V):
        if (u,v)!=(x,y):
            add(-U[u],-E[u][v],-W[v])
    return F,E

# For a nonstrong model, derive only valid connectivity clauses from
# concrete deletion sets; check they are violated before learning them.
def violated(rows,E):
    bad=set()
    tr=transpose(rows)
    for d in deletions:
        live=full^d
        root=(live&-live).bit_length()-1
        for rev,R in enumerate((rows,tr)):
            U=reach(R,root,live)
            if U!=live:
                W=live^U
                if rev:
                    U,W=W,U
                assert not any(rows[u]&W for u in bits(U))
                c={E[u][v] for u in bits(U) for v in bits(W)}-{-1}
                assert 1 not in c
                bad.add(tuple(sorted(c)))
    return sorted(bad)

def audit(rows):
    tr=transpose(rows)
    assert all(r.bit_count()==(3 if u in parts[0][0]+parts[1][0] else 4)
               and tr[u].bit_count()+r.bit_count()==7 for u,r in enumerate(rows))
    light=heavy=0
    internal=[0,0]
    cert={}
    bypass={}
    for d in deletions:
        live=full^d
        root=(live&-live).bit_length()-1
        assert reach(rows,root,live)==reach(tr,root,live)==live
    for u,r in enumerate(rows):
        for v in bits(r):
            rr=list(rows); rr[u]^=1<<v
            for d in deletions:
                if d&((1<<v)|(1<<u)):
                    continue
                U=reach(rr,u,full^d)
                if not U&(1<<v):
                    W=full^d^U
                    assert [(i,j) for i in bits(U) for j in bits(rows[i]&W)]==[(u,v)]
                    cert[u,v]=(d,U)
                    if r.bit_count()==tr[v].bit_count()==4:
                        heavy+=1
                        if (u<8)==(v<8):
                            internal[int(u>=8)]+=1
                    else:
                        light+=1
                    break
            else:
                bypass[u,v]=True
    return internal,light,heavy,cert,sorted(bypass)

def rup(F,proof):
    n=0
    h=sha256()
    with Minisat22(bootstrap_with=F) as ck:
        for line in list(proof)+["0"]:
            if line.startswith("d"):
                continue
            L=list(map(int,line.split()))
            assert L.pop()==0
            ok,_=ck.propagate(assumptions=[-z for z in L])
            if ok:
                return False,n,line[:80]
            n+=1
            h.update((line+"\n").encode())
            if not L:
                return True,n,h.hexdigest()[:20]
            ck.add_clause(L)

# Simultaneously permuting the 3 matched indices and freely permuting
# unmatched indices gives just five internal B->A arc orbits per side.
for side in (0,1):
    A,B=parts[side]
    for i,j in [(0,0),(0,1),(0,3),(3,0),(3,3)]:
        x,y=B[i],A[j]
        st=monotonic()
        F,E=build(x,y)
        extra=[]
        models=0
        with Glucose4(bootstrap_with=F,with_proof=True) as sol:
            while True:
                sol.conf_budget(180000)
                ans=sol.solve_limited()
                if ans is not True:
                    # For a clean proof replay, put every added globally
                    # valid cut in the input before generating a proof.
                    if ans is False:
                        with Glucose4(bootstrap_with=F+extra,with_proof=True) as replay:
                            assert replay.solve() is False
                            detail=rup(F+extra,replay.get_proof())
                    else:
                        detail="conflict budget, NOT an exclusion"
                    print("side,arc",side,(x,y),"SAT",ans,"CEGAR models",models,
                          "added cuts",len(extra),"RUP",detail,"sec",round(monotonic()-st,2),flush=True)
                    break
                m=set(z for z in sol.get_model() if z>0)
                rows=tuple(mask(j for j,z in enumerate(r) if z in m) for r in E)
                cuts=violated(rows,E)
                models+=1
                if not cuts:
                    internal,light,heavy,cert,rem=audit(rows)
                    assert (x,y) in cert
                    print("ATTAINED side,arc",side,(x,y),"rows",rows,"strong checks",len(deletions),
                          "critical internal by side",internal,"critical light/heavy",light,heavy,
                          "witness for selected arc (deletion,shore)",cert[x,y],
                          "removable arcs",rem,"sec",round(monotonic()-st,2),flush=True)
                    break
                for c in cuts:
                    sol.add_clause(c)
                    extra.append(list(c))
```
