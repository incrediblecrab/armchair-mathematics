```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

V = range(14)
A, B = set(range(7)), set(range(7,14))
K, L, S = {7,11,12}, {1,5,6}, {4,13}
baseH = {(7,0),(8,0),(8,1),(9,2),(10,3),(11,4),(12,4),(13,5),(13,6)}
named = {(11,12),(12,4),(11,7),(7,0),(0,3),(3,4),
         (11,13),(13,5),(5,2),(2,4)}

def run(extra, seconds):
    H = baseH | {extra}
    E = [(u,v) for u in V for v in V if u != v
         and not (u in B and v in A and (u,v) not in H)
         and not (u in K and v not in K|S and (u,v)!=(7,0))
         and not (v in L and u not in L|S and (u,v)!=(8,1))]
    I = range(len(E))
    heavy = [i for i in I if E[i] in H]
    fixed = {i for i in I if E[i] in H|named}
    pool=IDPool()
    d,c,t = [[pool.id((z,i)) for i in I] for z in 'dct']
    deadline=monotonic()+seconds
    with Solver(name='g4') as sat:
        def card(ids,k,eq):
            enc=CardEnc.equals if eq else CardEnc.atmost
            sat.append_formula(enc(lits=ids,bound=k,vpool=pool,
                                   encoding=EncType.seqcounter).clauses)
        for i in fixed: sat.add_clause([d[i]])
        card(c,1,True)
        card(t,3,True)
        for i in I:
            sat.add_clause([-c[i],d[i]])
            sat.add_clause([-t[i],d[i]])
        for v in V:
            out=[i for i in I if E[i][0]==v]
            inc=[i for i in I if E[i][1]==v]
            card([d[i] for i in out],3+(v in B),True)
            card([d[i] for i in inc],3+(v in A),True)
            for ii in (out,inc):
                card([j for i in ii for j in (c[i],t[i])],1,False)
            cross=([d[i] for i in out if E[i][1] in B] if v in A else
                   [d[i] for i in inc if E[i][0] in A])
            card(cross,1,False)

        # A unit vertex-split flow of value three gives a globally valid
        # bypass constraint. Only active original arcs carrying flow are used.
        def pack(res0, present, e):
            u,v=E[e]
            src,dst=2*u+1,2*v
            res=res0[:]
            res[src] &= ~(1<<dst)
            for _ in range(3):
                par=[-1]*28
                front=1<<src
                unseen=((1<<28)-1)^front
                while front and par[dst]<0:
                    nxt=0
                    while front:
                        b=front&-front
                        front-=b
                        x=b.bit_length()-1
                        ns=res[x]&unseen
                        unseen^=ns
                        nxt|=ns
                        while ns:
                            h=ns&-ns
                            ns-=h
                            par[h.bit_length()-1]=x
                    front=nxt
                if par[dst]<0: return None
                x=dst
                while x!=src:
                    y=par[x]
                    res[y]^=1<<x
                    res[x]|=1<<y
                    x=y
            used=tuple(i for i in present if i!=e and
                       not (res[2*E[i][0]+1] >> (2*E[i][1]) & 1))
            return used

        def basecut(present):
            adj=[0]*14
            for i in present:
                u,v=E[i]
                adj[u]|=1<<v
            for a,b in combinations(V,2):
                live=16383^(1<<a)^(1<<b)
                zz=live
                while zz:
                    root=zz&-zz
                    zz-=root
                    seen=front=root
                    while front:
                        bit=front&-front
                        front-=bit
                        new=adj[bit.bit_length()-1]&live&~seen
                        seen|=new
                        front|=new
                    if seen!=live:
                        return [d[i] for i,(u,v) in enumerate(E)
                                if seen>>u&1 and (live^seen)>>v&1]
            return None

        seenpacks=set()
        hist=Counter()
        def addpack(e,p,strict):
            key=(strict,e,p)
            if key in seenpacks: return
            seenpacks.add(key)
            # If every bypass arc exists, every sheet must lose at least
            # one edge of {e} U p. This requires the cycle or two distinct
            # transpositions. The relaxed screen exempts all four switches.
            hit=(*p,e)
            common=[-d[i] for i in p if i not in fixed]+[c[i] for i in hit]
            if not strict: common.append(t[e])
            tr=hit if strict else p
            for j in tr:
                sat.add_clause(common+[t[i] for i in tr if i!=j])

        for strict in (False,True):
            while monotonic()<deadline:
                if not sat.solve():
                    print("extra",extra,"UNSAT for",
                          "locally fixed" if strict else "globally fixed",
                          "screen over ALL compatible strong named seeds;",
                          "stats",dict(hist),"packing constraints",len(seenpacks),
                          flush=True)
                    return
                model=set(sat.get_model())
                D={i for i in I if d[i] in model}
                cy=next(i for i in I if c[i] in model)
                tr=[i for i in I if t[i] in model]
                assert len(tr)==3 and cy not in tr
                hist['models']+=1
                found=False
                for stationary in tr:
                    dep={cy,*tr}-{stationary}
                    present=sorted(D-dep)
                    res=[0]*28
                    for v in V: res[2*v]=1<<(2*v+1)
                    for i in present:
                        u,v=E[i]
                        res[2*u+1]|=1<<(2*v)
                    for e in heavy:
                        if e in dep or (not strict and e==stationary): continue
                        p=pack(res,present,e)
                        if p is not None:
                            addpack(e,p,strict)
                            found=True
                if found: continue
                cut=basecut(D)
                if cut is not None:
                    sat.add_clause(cut)
                    hist['bad_base']+=1
                    continue
                print("extra",extra,"survives",
                      "locally fixed" if strict else "globally fixed",
                      "rows",[sum(1<<E[i][1] for i in D if E[i][0]==u) for u in V],
                      "cycle",E[cy],"transpositions",[E[i] for i in tr],
                      "stats",dict(hist),"packings",len(seenpacks),flush=True)
                break
            else:
                print("extra",extra,"TIME CAP, not an exclusion; stats",dict(hist),
                      "packings",len(seenpacks),flush=True)
                return

for extra in [(9,3),(10,2)]:
    run(extra,130)
```
