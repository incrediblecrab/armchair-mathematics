```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="mc7-ap5-"))
src = r'''
from itertools import combinations as C, product
from time import monotonic
from threading import Timer
from hashlib import sha256
from pathlib import Path
from pysat.solvers import Glucose4, Minisat22
from pysat.formula import IDPool
from pysat.card import CardEnc

def run(occupied):
    start = monotonic()
    V = range(26)
    P = IDPool()
    new = P.id
    F = []
    add = F.append
    B = [[0]*26 for _ in V]
    for i,j in C(V,2):
        B[i][j] = B[j][i] = new()

    def one(xs):
        add(list(xs))
        for x,y in C(xs,2):
            add([-x,-y])

    def ge(xs,k):
        F.extend(CardEnc.atleast(xs,bound=k,vpool=P).clauses)

    def AND(xs):
        z = new()
        for x in xs:
            add([-z,x])
        add([z]+[-x for x in xs])
        return z

    def OR(xs):
        z = new()
        for x in xs:
            add([-x,z])
        add([-z]+list(xs))
        return z

    # Return exact unary prefix counts, truncated at cap.
    def counts(xs,cap):
        prev = []
        out = []
        for x in xs:
            row = []
            for t in range(1,min(cap,len(prev)+1)+1):
                z = new()
                a = prev[t-1] if t <= len(prev) else None
                b = prev[t-2] if t >= 2 else None
                if a is not None:
                    add([-a,z])
                add(([-b] if b is not None else [])+[-x,z])
                add(([a] if a is not None else [])+[x,-z])
                if b is not None:
                    add(([a] if a is not None else [])+[b,-z])
                row.append(z)
            out.append(row)
            prev = row
        return out

    # Compact consequences equivalent on edge variables to ALL copy clauses.
    # A red MC7 splits at its fourth vertex into two forward 3-edge paths.
    reach = {(i,j):-B[i][j] for i,j in C(V,2)}
    for d in (2,3):
        prev,reach = reach,{}
        for i,j in C(V,2):
            if j-i < d:
                continue
            z = reach[i,j] = new()
            for u in range(i+d-1,j):
                add([-prev[i,u],B[u][j],z])
    for i,m,j in C(V,3):
        if m-i >= 3 and j-m >= 3:
            add([-reach[i,m],-reach[m,j],B[i][j]])

    # a< b< c< d< e, edges ae,be,bd,cd. Never rotate this order.
    outer,inner = {},{}
    for b,e in C(V,2):
        if b:
            z = outer[b,e] = new()
            for a in range(b):
                add([-B[a][e],-B[b][e],z])
        if e-b >= 2:
            z = inner[b,e] = new()
            for c in range(b+1,e):
                add([-B[c][e],-B[b][e],z])
    for b,d,e in C(V,3):
        if (b,d) in inner and (b,e) in outer:
            add([-inner[b,d],-outer[b,e]])

    low = []
    for h in V:
        scan = [(h+s)%26 for s in range(1,26)]
        nblue = counts([B[h][x] for x in scan],6)[-1]
        add([nblue[4]])
        low.append(-nblue[5])

        # Five rank classes on red neighbours in clockwise order.
        lab = {x:[new() for _ in range(5)] for x in scan}
        upper = {}
        for x in scan:
            one([B[h][x]]+lab[x])
            upper[x] = [OR(lab[x][r+1:]) for r in range(4)]
        for x,y in C(scan,2):
            for r in range(5):
                add([-lab[x][r],B[x][y],B[h][y]]+
                    ([upper[y][r]] if r<4 else []))
        cs = [counts([lab[x][r] for x in scan],5) for r in range(5)]
        for rows in cs:
            add([-rows[-1][4]])
            add([-low[h],rows[-1][3]])
        # In a packed neighbourhood each rank occurs four times. If a
        # prefix has more of rank r+1 than r, its r+1's followed by the
        # remaining r's are a blue clique of at least five vertices.
        for r in range(4):
            for a,b in zip(cs[r],cs[r+1]):
                for u,v in zip(a[:4],b[:4]):
                    add([-low[h],-v,u])
    ge(low,12)

    A = [[new() for x in V] for h in range(3)]
    for row in A:
        one(row)
        for x in V:
            add([-row[x],low[x]])
    for r in range(2):
        for x in V:
            for y in range(x+1):
                add([-A[r][x],-A[r+1][y]])
    for r,s in C(range(3),2):
        for x,y in C(V,2):
            add([-A[r][x],-A[s][y],-B[x][y]])

    rn = [[new() for x in V] for r in range(3)]
    for r in range(3):
        for h in V:
            for x in V:
                if x == h:
                    add([-A[r][h],-rn[r][x]])
                else:
                    add([-A[r][h],-rn[r][x],-B[h][x]])
                    add([-A[r][h],rn[r][x],B[h][x]])
    common = [AND([rn[r][x] for r in range(3)]) for x in V]
    ge(common,8)
    left = [[OR(A[r][:x]) for x in V] for r in range(3)]
    seg = [[],[],[],[]]
    for x in V:
        u,v,w = [left[r][x] for r in range(3)]
        for row,cond in zip(seg,([u,-v],[v,-w],[w],[-u])):
            row.append(AND([common[x]]+cond))
    # For the wraparound gap the high segment precedes the low segment.
    gaps = [list(zip(V,seg[0])),list(zip(V,seg[1])),
            list(zip(V,seg[2]))+list(zip(V,seg[3]))]
    profiles = [p for p in product(range(4),repeat=3)
                if sum(p)==3 and sum(t>0 for t in p)==occupied]
    choices = [new() for p in profiles]
    one(choices)
    for g,items in enumerate(gaps):
        active = OR([m for x,m in items])
        cap = max(p[g] for p in profiles)
        labels = []
        for x,m in items:
            row = [new() for _ in range(cap)]
            one([-m]+row)
            labels.append(row)
        for p,q in zip(profiles,choices):
            add([-q,active if p[g] else -active])
            for row in labels:
                for z in row[p[g]:]:
                    add([-q,-z])
        for i,j in C(range(len(items)),2):
            x,y = items[i][0],items[j][0]
            if x != y:
                for t in range(cap):
                    for z in labels[j][:t+1]:
                        add([-labels[i][t],-z,B[x][y]])
        for t in range(cap):
            F.extend(CardEnc.atmost([row[t] for row in labels],
                                    bound=4,vpool=P).clauses)

    # Count anchor triples already eliminated by capacity, without fixing
    # a single edge. Also omit these impossible selector combinations.
    feasible = 0
    for a,b,c in C(V,3):
        sizes = (b-a-1,c-b-1,25-c+a)
        good = any(all(not t or s for t,s in zip(p,sizes))
                   and sum(min(s,4*t) for t,s in zip(p,sizes))>=8
                   for p in profiles)
        if good:
            feasible += 1
        else:
            add([-A[0][a],-A[1][b],-A[2][c]])

    def explicit():
        for a,b,c,d,e in C(V,5):
            yield [-B[a][e],-B[b][e],-B[b][d],-B[c][d]]
        for a,b,c,d,e,f,g in C(V,7):
            yield [B[a][b],B[b][c],B[c][d],B[d][e],B[e][f],B[f][g],B[a][g]]

    print("occupied",occupied,"caps",profiles,"capacity-feasible triples",
          feasible,"of 2600; variables",P.top,"auxiliary CNF clauses",len(F),
          flush=True)
    # Keep every explicit copy clause in the full instance. Search its
    # equivalent factored subformula to avoid watching 723580 redundant
    # clauses. Check any refutation independently on the full instance.
    chk = Minisat22(bootstrap_with=F)
    ncopy = 0
    for clause in explicit():
        chk.add_clause(clause)
        ncopy += 1
    print("explicit copy clauses",ncopy,flush=True)
    with Glucose4(bootstrap_with=F,with_proof=True) as S:
        alarm = Timer(max(0.1,269-(monotonic()-start)),S.interrupt)
        alarm.daemon = True
        alarm.start()
        ans = S.solve_limited(expect_interrupt=True)
        alarm.cancel()
        print("SAT result",ans,"seconds",round(monotonic()-start,2),
              "conflicts",S.accum_stats()['conflicts'],flush=True)
        if ans is True:
            pos = {i for i in S.get_model() if i>0}
            blue = [[i!=j and B[i][j] in pos for j in V] for i in V]
            redcount = sum(all(not blue[t[i]][t[(i+1)%7]] for i in range(7))
                           for t in C(V,7))
            bluecount = sum(blue[a][e] and blue[b][e] and blue[b][d] and blue[c][d]
                            for a,b,c,d,e in C(V,5))
            anchors = [next(x for x in V if row[x] in pos) for row in A]
            a,b,c = anchors
            common2 = [x for x in V if x not in anchors and
                       not any(blue[x][y] for y in anchors)]
            sizes = [sum(a<x<b for x in common2),sum(b<x<c for x in common2),
                     sum(x>c or x<a for x in common2)]
            print("anchors (1-based)",[x+1 for x in anchors],"degrees",
                  [sum(blue[x]) for x in anchors],"common gap sizes",sizes,
                  "copy counts",redcount,bluecount)
            print("blue rows, hex, bit j = zero-based vertex j:",
                  ' '.join(format(sum(1<<j for j in V if row[j]),'x') for row in blue))
            assert (redcount,bluecount)==(0,0) and sum(t>0 for t in sizes)==occupied
        elif ans is False:
            proof = S.get_proof()
            pf = Path(__file__).with_name("gap%d.rup"%occupied)
            pf.write_text('\n'.join(proof)+'\n')
            print("trace",pf,"sha256",sha256(pf.read_bytes()).hexdigest(),flush=True)
            steps = 0
            for line in proof:
                if line.startswith("d"):
                    continue
                q = list(map(int,line.split()))
                assert q.pop()==0
                # A nonempty RUP step is valid iff unit propagation conflicts
                # on its negation. On adding a final unit the checker may
                # already reach root conflict, which completes the proof.
                ok,_ = chk.propagate(assumptions=[-x for x in q])
                if ok:
                    print("NOT RUP-verified at step",steps+1,flush=True)
                    break
                steps += 1
                if not chk.add_clause(q,no_return=False):
                    print("CHECKED root contradiction after",steps,"RUP additions",flush=True)
                    break
            else:
                print("no verified terminal contradiction",flush=True)
    chk.delete()
'''
script = work / "experiment.py"
script.write_text(src)
print("Reusable script:", script, flush=True)
ns = {"__file__": str(script)}
exec(compile(src, str(script), "exec"), ns)
ns["run"](3)
```
