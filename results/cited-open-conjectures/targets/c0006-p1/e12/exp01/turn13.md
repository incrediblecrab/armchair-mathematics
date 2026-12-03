```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = monotonic()
V = range(25)
E = list(combinations(V,2))
T = list(combinations(V,3))
walk = (0,7,1,6,2,5,3,4)
P1,P3,P13 = (0,0,1),(0,0,3),(0,1,3)

# Previous branch exclusions apply to EVERY saturated triangle in
# the same graph, not just our initial anchors. Defect on uv is
# 7-|Nred(u) intersect Nred(v)|. First test each anchor with the
# entire remaining profile alphabet. Only unconditional exclusions
# may shrink that alphabet for other branches.
def build(edges, anchor, alphabet):
    p = IDPool()
    s = Solver(name="m22")
    add0 = s.add_clause
    K = p.id()
    add0([K])
    def add(xs):
        if K not in xs:
            add0([x for x in xs if x!=-K])
    def AND(xs):
        if -K in xs: return -K
        a = list(dict.fromkeys(x for x in xs if x!=K))
        if not a: return K
        if len(a)==1: return a[0]
        if any(-x in a for x in a): return -K
        z = p.id()
        for x in a: add0([-z,x])
        add0([z]+[-x for x in a])
        return z
    def tally(bits,cap):
        fixed = bits.count(K)
        old = [K]*min(fixed,cap)
        for x in bits:
            if abs(x)==K: continue
            new = [K]*min(fixed,cap)
            for h in range(len(new),min(cap,len(old)+1)):
                a = old[h] if h<len(old) else -K
                b = old[h-1] if h else K
                if b==K and a==-K:
                    new.append(x)
                    continue
                z = p.id()
                add([-a,z]); add([-b,-x,z])
                add([-z,a,b]); add([-z,a,x])
                new.append(z)
            old = new
        return old+[-K]*(cap-len(old))
    def exact(bits,k):
        q = tally(bits,k+1)
        if k: add([q[k-1]])
        add([-q[k]])
    def cap(xs,k):
        k -= xs.count(K)
        xs = [x for x in xs if abs(x)!=K]
        if k<0: add([])
        elif k==0:
            for x in xs: add([-x])
        elif k<len(xs):
            s.append_formula(CardEnc.atmost(xs,k,vpool=p,encoding=EncType.seqcounter).clauses)

    classes,groups = [],[]
    nex = 3
    for i,k in enumerate(anchor):
        A = list(range(nex,nex+6-k)); nex+=6-k
        U = list(range(nex,nex+k)); nex+=k
        W = list(range(nex,nex+k)); nex+=k
        classes.extend((set([i]+A+U),set([i]+A+W)))
        groups.extend((A,U,W))
    groups.append(list(range(nex,25)))
    def edge(i,j): return (i,j) if i<j else (j,i)
    fr,fb,arcs = set(),set(),set()
    for i in range(3):
        U,W = classes[2*((i+1)%3)],classes[2*((i+2)%3)+1]
        for j in V:
            if i==j: continue
            if j in U: fr.add(edge(i,j)); arcs.add((i,j))
            elif j in W: fr.add(edge(i,j)); arcs.add((j,i))
            else: fb.add(edge(i,j))
    for C in classes:
        fb.update(combinations(sorted(C),2))
    assert not fr&fb
    R = [[-K]*25 for _ in V]
    O = [[-K]*25 for _ in V]
    D,L = {},{}
    for i,j in E:
        r = R[i][j] = R[j][i] = K if (i,j) in fr else -K if (i,j) in fb else p.id()
        d = D[i,j] = K if (i,j) in arcs else -K if (j,i) in arcs else p.id()
        O[i][j],O[j][i] = AND([r,d]),AND([r,-d])
        l = p.id()
        L[i,j],L[j,i] = l,-l

    F,H,sat = {},{},[]
    for h in (0,1):
        loss = []
        for v in V:
            q = tally([O[v][u] if h==0 else O[u][v] for u in V if u!=v],8)
            add([-q[7]])
            F[v,h],H[v,h] = q[6],q[5]
            loss.extend(-x for x in q[:7])
        exact(loss,175-edges)
    for v in V: sat.append(AND([F[v,0],F[v,1]]))
    # Rename interchangeable outsiders: saturated first, and among
    # equal-status outsiders use actual order. This does not fix a cut.
    for G in groups:
        for i,j in zip(G,G[1:]):
            add([-sat[j],sat[i]])
            add([-sat[j],L[i,j]])
            add([sat[i],L[i,j]])

    flip = p.id()
    for a,b,c in T:
        add([-L[a,b],-L[b,c],L[a,c]])
        add([L[a,b],L[b,c],-L[a,c]])
        if sum(R[i][j]!=-K for i,j in ((a,b),(b,c),(a,c)))<2: continue
        cw = p.id()
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            add([-L[i,j],-L[j,k],cw])
            add([L[i,j],L[j,k],-cw])
        z = p.id()
        for x,y,t in ((cw,flip,z),(-cw,-flip,z),(cw,-flip,-z),(-cw,flip,-z)):
            add([-x,-y,t])
        for i,j,k,d in ((a,b,c,D[a,b]),(b,c,a,D[b,c]),(a,c,b,-D[a,c])):
            pre = [-R[i][k],-R[k][j]]
            add(pre+[-z,d]); add(pre+[z,-d])
        if all(R[i][j]!=-K for i,j in ((a,b),(a,c),(b,c))):
            for i,j,k in permutations((a,b,c)):
                add([-O[i][j],-O[j][k],-O[i][k]])

    # An edge label is optional unless used by a fully saturated
    # triangle. Label d, when set, certifies its EXACT codegree 7-d.
    # In particular d=0 identifies whole oriented neighbour classes,
    # not just the seven un-oriented incidences counted by the counter.
    defects = sorted({d for t in alphabet for d in t})
    lab = {}
    for i,j in E:
        if R[i][j]==-K: continue
        q = tally([AND([R[i][u],R[j][u]]) for u in V if u!=i and u!=j],8)
        for d in defects:
            h = 7-d
            lab[i,j,d] = AND([q[h-1],-q[h]])
        if 0 in defects:
            for a,b in ((i,j),(j,i)):
                pre = [-lab[i,j,0],-O[a][b],-sat[a],-sat[b]]
                for w in V:
                    if w not in (a,b):
                        add(pre+[-O[w][a],O[b][w]])
                        add(pre+[-O[b][w],O[w][a]])
    # Cardinality-3 truth table: one label per triangle edge, then
    # exclude exactly the codegree multisets outside the alphabet.
    from itertools import combinations_with_replacement
    badpat = [x for x in combinations_with_replacement(defects,3) if x not in alphabet]
    for a,b,c in T:
        es = ((a,b),(a,c),(b,c))
        if any(R[i][j]==-K for i,j in es): continue
        pre = [-sat[a],-sat[b],-sat[c]]+[-R[i][j] for i,j in es]
        for i,j in es: add(pre+[lab[i,j,d] for d in defects])
        for u in badpat:
            for pat in set(permutations(u)):
                add(pre+[-lab[i,j,d] for (i,j),d in zip(es,pat)])
    for i in range(3):
        a,b = edge((i+1)%3,(i+2)%3)
        add([lab[a,b,anchor[i]]])

    # Hajnal intersection bounds for the full classes containing v.
    cov = {(x,d,v):AND([F[x,d],O[x][v] if d==0 else O[v][x]])
           for x in V for d in (0,1) for v in V if v!=x}
    for v in V:
        opts = []
        for w in V:
            if w==v or R[v][w]==K or any(v in C and w not in C for C in classes):
                continue
            z = p.id()
            opts.append(z)
            for x in V:
                if x!=v:
                    for d in (0,1):
                        add([-z,-cov[x,d,v],O[x][w] if d==0 else O[w][x]])
        for d in (0,1): add([-F[v,d],-H[v,1-d]]+opts)
        add([-sat[v]]+opts)
        for i in range(len(opts)): add([-sat[v]]+opts[:i]+opts[i+1:])

    distinct = sorted(set(tuple(sorted(C)) for C in classes))
    for A,B in combinations(distinct,2):
        Q = sorted(set(A)|set(B))
        cap([-R[i][j] for i,j in combinations(Q,2)],comb(len(Q),2)-comb(len(Q)-6,2))
    for C in distinct:
        pos = {}
        for u in C:
            q = [K]+tally([L[z,u] for z in C if z!=u],6)+[-K]
            for j in range(7): pos[u,j] = AND([q[j],-q[j+1]])
        for x in V:
            if x in C: continue
            q = [K]+tally([L[z,x] for z in C],7)+[-K]
            hit = [p.id() for _ in C]
            for j,z in enumerate(hit):
                for v in C: add([-pos[v,j],-z,R[x][v]])
            for j in range(8):
                ix = walk.index(j)
                nbr = [walk[k] for k in (ix-1,ix+1) if 0<=k<8]
                add([-q[j],q[j+1]]+[hit[k-int(k>j)] for k in nbr])

    blue = [(i,j) for i in V for j in V if i!=j and R[i][j]!=K]
    old = {e:AND([L[e],-R[e[0]][e[1]]]) for e in blue}
    for t in range(2,8):
        new = {e:p.id() for e in blue} if t!=7 else {}
        for (i,j),q in old.items():
            for z in V:
                if z==i or z==j: continue
                e = (z,j) if t%2==0 else (i,z)
                if R[e[0]][e[1]]==K: continue
                add([-q,-L[i,z],-L[z,j],R[e[0]][e[1]]]+([new[e]] if t!=7 else []))
        old = new
    return s,R,L,flip,K

def certify(R,L,model,edges):
    pos = {x for x in model if x>0}
    def holds(x): return (abs(x) in pos)==(x>0)
    order = sorted(V,key=lambda v:sum(holds(L[x,v]) for x in V if x!=v))
    red = [[holds(R[x][y]) for y in order] for x in order]
    rc = sum(red[a][b] and red[b][c] and red[c][d] and red[d][a]
             for a,b,c,d in combinations(V,4))
    bc = sum(not(red[a][h] or red[b][h] or red[b][g] or red[c][g] or
                 red[c][f] or red[d][f] or red[d][e])
             for a,b,c,d,e,f,g,h in combinations(V,8))
    mask = sum(1<<j for j,(a,b) in enumerate(E) if red[a][b])
    print("CANDIDATE lex-pair little-endian red mask",hex(mask),
          "MC4",rc,"/",comb(25,4),"standard AP8",bc,"/",comb(25,8),
          "anchor ranks",tuple(order.index(x)+1 for x in range(3)),flush=True)
    assert rc==bc==0 and mask.bit_count()==edges

def run(edges,t,alpha,seconds):
    s,R,L,f,K = build(edges,t,alpha)
    end = min(start+268,monotonic()+seconds)
    ruled = set()
    found = False
    while monotonic()<end and len(ruled)<2 and not found:
        for d in (f,-f):
            if d in ruled: continue
            s.conf_budget(2500)
            ans = s.solve_limited(assumptions=[d])
            if ans is False:
                ruled.add(d)
                s.add_clause([-d])
            elif ans is True:
                certify(R,L,s.get_model(),edges)
                found=True
                break
            if monotonic()>=end: break
    print("edges",edges,"anchor",t,"allowed at EVERY saturated triangle",sorted(alpha),
          "UNSAT directions",(f in ruled,-f in ruled),
          "conflicts",s.accum_stats()["conflicts"],"s",round(monotonic()-start,1),flush=True)
    s.delete()
    return found,len(ruled)==2

unconditional = {}
found = False
for edges,profiles in ((172,[P1,P3]),(171,[P13,P3,P1])):
    alpha = set(profiles)
    for t in profiles:
        found,unsat = run(edges,t,alpha,23)
        if found: break
        if unsat: alpha.remove(t)
    unconditional[edges] = alpha.copy()
    if found: break
print("unconditionally surviving profiles",unconditional,flush=True)

# If more than one profile survives, partition by the largest profile
# present under the priority below. The singleton-alphabet branch may
# exploit global homogeneity even when the unrestricted anchor times out.
if not found:
    for edges,alpha in unconditional.items():
        order = [t for t in (P1,P3,P13) if t in alpha]
        active = set()
        for t in order:
            active.add(t)
            if monotonic()-start>264: break
            tm = max(3,min(42,(265-(monotonic()-start))/
                           max(1,sum(len(a) for e,a in unconditional.items() if e>0)
                               -len(active)+1)))
            found,unsat = run(edges,t,active,tm)
            print("highest-present-profile branch",edges,t,
                  "UNSAT" if unsat else "SAT" if found else "UNKNOWN",flush=True)
            if found: break
        if found or monotonic()-start>264: break
```
