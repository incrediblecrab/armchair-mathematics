```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = monotonic()
walk = (0,7,1,6,2,5,3,4)

def build(n, profile, loss):
    V = range(n)
    E = list(combinations(V,2))
    T = list(combinations(V,3))
    p = IDPool()
    s = Solver(name="m22")
    add = s.add_clause
    def conj(xs):
        z = p.id()
        for x in xs: add([-z,x])
        add([z]+[-x for x in xs])
        return z
    def tally(bits,k):
        old = []
        for x in bits:
            new = [p.id() for _ in range(min(k,len(old)+1))]
            for h,z in enumerate(new):
                a = old[h:h+1]
                b = old[h-1:h] if h else []
                if a: add([-a[0],z])
                add([-x,z]+[-y for y in b])
                add([-z,x]+a)
                if b: add([-z]+a+b)
            old = new
        return old
    def atmost(xs,k):
        if k<0: add([])
        elif k==0:
            for x in xs: add([-x])
        elif k<len(xs):
            s.append_formula(CardEnc.atmost(xs,k,vpool=p,encoding=EncType.seqcounter).clauses)
    def exact(q,h):
        return ([q[h-1]] if h else [])+([-q[h]] if h<len(q) else [])

    # Vertex names and physical ranks are separate. A single joint SAT
    # problem chooses the graph AND its linear order; failed sample
    # graphs are not used to exclude an entire attachment profile.
    R = [[0]*n for _ in V]
    O = [[0]*n for _ in V]
    D,L = {},{}
    for a,b in E:
        e = R[a][b] = R[b][a] = p.id()
        d = D[a,b] = p.id()
        O[a][b] = conj([e,d])
        O[b][a] = conj([e,-d])
        l = p.id()
        L[a,b],L[b,a] = l,-l

    classes,groups,common = [],[],[]
    nxt = 3
    for i,k in enumerate(profile):
        A = list(range(nxt,nxt+6-k)); nxt += 6-k
        U = list(range(nxt,nxt+k)); nxt += k
        W = list(range(nxt,nxt+k)); nxt += k
        common.append(A)
        groups.extend((A,U,W))
        classes.extend((set(A+U+[i]),set(A+W+[i])))
    assert nxt<=n
    groups.append(list(range(nxt,n)))
    # Sort only indistinguishable vertex NAMES in their actual physical
    # order. The three anchors need not occur first, last, or in this order.
    for G in groups:
        for i,j in zip(G,G[1:]): add([L[i,j]])
    fr,fb = set(),set()
    def edge(a,b): return (a,b) if a<b else (b,a)
    for i in range(3):
        U,W = classes[2*((i+1)%3)],classes[2*((i+2)%3)+1]
        for j in V:
            if i==j: continue
            e = edge(i,j)
            if j in U: add([O[i][j]]); fr.add(e)
            elif j in W: add([O[j][i]]); fr.add(e)
            else: add([-R[i][j]]); fb.add(e)
    for C in classes:
        for i,j in combinations(sorted(C),2):
            add([-R[i][j]]); fb.add((i,j))
    assert not fr&fb

    # Permit the abstract arrow convention to be either clockwise or
    # counterclockwise. This lets one sorted unranked profile represent
    # its six name permutations WITHOUT reflecting any ordered blue path.
    flip = p.id()
    for a,b,c in T:
        add([-L[a,b],-L[b,c],L[a,c]])
        add([L[a,b],L[b,c],-L[a,c]])
        cw = p.id()
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            add([-L[i,j],-L[j,k],cw])
            add([L[i,j],L[j,k],-cw])
        sign = p.id()
        add([-cw,-flip,sign]); add([cw,flip,sign])
        add([-cw,flip,-sign]); add([cw,-flip,-sign])
        for i,j,k,d in ((a,b,c,D[a,b]),(b,c,a,D[b,c]),(a,c,b,-D[a,c])):
            if edge(i,k) in fb or edge(j,k) in fb: continue
            pre = [-R[i][k],-R[j][k]]
            add(pre+[-sign,d]); add(pre+[sign,-d])
        # Every red triangle must be a directed cycle.
        if not any(e in fb for e in ((a,b),(a,c),(b,c))):
            for i,j,k in permutations((a,b,c)):
                add([-O[i][j],-O[j][k],-O[i][k]])

    full,six,covered = {},{},{}
    for d in (0,1):
        missed = []
        for v in V:
            bits = {w:(O[v][w] if d==0 else O[w][v]) for w in V
                    if w!=v and edge(w,v) not in fb}
            q = tally(list(bits.values()),8)
            assert len(q)>=7
            if len(q)==8: add([-q[7]])
            full[v,d],six[v,d] = q[6],q[5]
            missed.extend(-x for x in q[:7])
            for w,x in bits.items(): covered[v,d,w] = conj([q[6],x])
        q = tally(missed,loss+1)
        for x in exact(q,loss): add([x])

    # The common intersection of all full 7-cliques containing v has
    # size >=14-|Nblue[v]| when the family is nonempty. This gives two
    # witnesses at degree 14, one at degree 13, for n=25. Keep their
    # identities variable rather than sorting them separately.
    if n==25:
        for v in V:
            opts = []
            for w in V:
                if w==v or edge(v,w) in fr: continue
                if any(v in C and w not in C for C in classes): continue
                z = p.id(); opts.append(z)
                for x in V:
                    for d in (0,1):
                        cov = covered.get((x,d,v))
                        if cov is None: continue
                        if x==w or edge(x,w) in fb: add([-z,-cov])
                        else: add([-z,-cov,O[x][w] if d==0 else O[w][x]])
            for d in (0,1): add([-full[v,d],-six[v,1-d]]+opts)
            for i in range(len(opts)):
                add([-full[v,0],-full[v,1]]+opts[:i]+opts[i+1:])
            if not opts: add([-full[v,0],-full[v,1]])

    # Induced density and exact one-outsider ordered AP constraints for
    # EACH of the six known 7-cliques. At slot h, a path on C+x exists
    # iff x is blue to its one or two neighbours in the fixed AP8.
    distinct = sorted(set(tuple(sorted(C)) for C in classes))
    for A,B in combinations(distinct,2):
        es = list(combinations(sorted(set(A)|set(B)),2))
        req = comb(len(set(A)|set(B))-6,2)-sum(e in fr for e in es)
        free = [-R[a][b] for a,b in es if (a,b) not in fr|fb]
        if req>0: atmost(free,len(free)-req)
    for C in distinct:
        pos = {}
        for u in C:
            cnt = tally([L[z,u] for z in C if z!=u],6)
            for j in range(7): pos[u,j] = conj(exact(cnt,j))
        for x in V:
            if x in C: continue
            cnt = tally([L[z,x] for z in C],7)
            hit = [p.id() for j in range(7)]
            for j,h in enumerate(hit):
                for u in C:
                    add([-pos[u,j],-h,R[x][u]])
            for slot in range(8):
                ix = walk.index(slot)
                near = [walk[k] for k in (ix-1,ix+1) if 0<=k<8]
                add([-z for z in exact(cnt,slot)]+[hit[k-(k>slot)] for k in near])

    # Every state is a blue edge with its smaller endpoint named first.
    # Extensions move strictly inside it. Only the standard orientation
    # is tested, for both values of the abstract direction convention.
    blue = [(i,j) for i in V for j in V if i!=j and edge(i,j) not in fr]
    old = {e:conj([L[e],-R[e[0]][e[1]]]) for e in blue}
    for t in range(2,8):
        new = {e:p.id() for e in blue} if t!=7 else {}
        for (i,j),q in old.items():
            for z in V:
                if z==i or z==j: continue
                e = (z,j) if t%2==0 else (i,z)
                f = edge(*e)
                if f in fr: continue
                add([-q,-L[i,z],-L[z,j]]+([] if f in fb else [R[e[0]][e[1]]])
                    +([new[e]] if t!=7 else []))
        old = new
    return s,R,L,flip

def certify(n,R,L,model):
    yes = {x for x in model if x>0}
    def holds(x): return (abs(x) in yes)==(x>0)
    order = sorted(range(n),key=lambda v:sum(holds(L[x,v]) for x in range(n) if x!=v))
    red = [[R[x][y] in yes for y in order] for x in order]
    rc = sum(red[a][b] and red[b][c] and red[c][d] and red[d][a]
             for a,b,c,d in combinations(range(n),4))
    bc = sum(not(red[a][h] or red[b][h] or red[b][g] or red[c][g]
                 or red[c][f] or red[d][f] or red[d][e])
             for a,b,c,d,e,f,g,h in combinations(range(n),8))
    mask = sum(1<<j for j,(a,b) in enumerate(combinations(range(n),2)) if red[a][b])
    print("verified n",n,"lex-pair little-endian red mask",hex(mask),
          "MC4",rc,"/",comb(n,4),"standard AP8",bc,"/",comb(n,8),
          "anchor ranks",tuple(order.index(x)+1 for x in (0,1,2)),flush=True)
    assert rc==bc==0
    return mask

# Positive control in BOTH conventions, with the linear order free.
s,R,L,f = build(21,(0,0,0),0)
for sign in (f,-f):
    assert s.solve(assumptions=[sign])
    assert certify(21,R,L,s.get_model()).bit_count()==147
s.delete()

# Only profile/edge levels not already refuted by the unranked tests.
branches = {173:[(0,0,4),(0,1,3)],
            172:[(0,0,4),(0,1,3),(0,0,3),(0,0,1),(0,0,0)],
            171:[(0,0,4),(0,1,3),(0,2,2),(0,0,3),(0,0,2),(0,0,1),(0,0,0)]}
status = {}
found = False
for edges in branches:
    for t in branches[edges]:
        if monotonic()-start>261 or found: break
        s,R,L,f = build(25,t,175-edges)
        end = min(start+263,monotonic()+({173:22,172:16,171:14}[edges]))
        # f is a convention, not a rank symmetry. Keep separate results
        # unless all values have been ruled out.
        ruled = set()
        while monotonic()<end and len(ruled)<2 and not found:
            for sign in (f,-f):
                if sign in ruled: continue
                s.conf_budget(1800)
                ans = s.solve_limited(assumptions=[sign])
                if ans is False:
                    ruled.add(sign)
                    s.add_clause([-sign])
                elif ans is True:
                    assert certify(25,R,L,s.get_model()).bit_count()==edges
                    found = True
                    break
                if monotonic()>=end: break
        res = tuple(sign in ruled for sign in (f,-f))
        status[edges,t] = res
        print("edges",edges,"profile",t,"conventions UNSAT",res,
              "conflicts",s.accum_stats()["conflicts"],"elapsed",round(monotonic()-start,1),
              flush=True)
        s.delete()
    if found or monotonic()-start>261: break
print("joint graph/order branch census",dict(Counter(status.values())),
      "not started",sum(map(len,branches.values()))-len(status),"counterexample",found)
```
