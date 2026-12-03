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
H0 = {(7,0),(8,0),(8,1),(9,2),(10,3),(11,4),(12,4),(13,5),(13,6)}
perms = [(0,1,2),(1,2,0),(1,0,2),(0,2,1),(2,1,0)]

def masks(n):
    sep = [s for k in range(3) for s in combinations(range(n),k)]
    allbits = (1<<len(sep))-1
    live = [sum(1<<j for j,s in enumerate(sep) if v not in s) for v in range(n)]
    root = []
    left = allbits
    for m in live:
        root.append(left&m)
        left &= ~m
    return sep, live, root

s14,l14,_ = masks(14)
s42,l42,r42 = masks(42)
af = (1<<len(s14))-1
lf,rf = l14+[af], [0]*14+[af]

def missed(edges,live,root,reverse):
    row = [[] for _ in live]
    for x,y,_ in edges:
        if reverse: x,y=y,x
        row[y].append(x)
    seen = root[:]
    while True:
        change = False
        for y,adj in enumerate(row):
            a = seen[y]
            for x in adj: a |= seen[x]
            a &= live[y]
            if a!=seen[y]:
                seen[y]=a
                change=True
        if not change: break
    bad = 0
    for x,y in zip(live,seen): bad |= x^y
    return bad,seen

def network(n,edges):
    adj = [0]*(2*n)
    for x in range(n): adj[2*x]=1<<(2*x+1)
    for u,v,_ in edges: adj[2*u+1] |= 1<<(2*v)
    return adj

def pack(net,edges,arc):
    u,v,_ = arc
    src,dst=2*u+1,2*v
    adj=net[:]
    adj[src] &= ~(1<<dst)
    for _ in range(3):
        par=[-1]*len(adj)
        front=1<<src
        unseen=((1<<len(adj))-1)^front
        while front and par[dst]<0:
            nxt=0
            while front:
                b=front&-front
                front-=b
                x=b.bit_length()-1
                ns=adj[x]&unseen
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
            adj[y]^=1<<x
            adj[x]|=1<<y
            x=y
    return frozenset(f for x,y,f in edges if (x,y)!=(u,v)
                     and not (adj[2*x+1]>>(2*y)&1))

def run(extra,seconds):
    H=H0|{extra}
    E=[(u,v) for u in V for v in V if u!=v
       and not (u in B and v in A and (u,v) not in H)
       and not (u in K and v not in K|S and (u,v)!=(7,0))
       and not (v in L and u not in L|S and (u,v)!=(8,1))]
    I=range(len(E))
    heavy={i for i in I if E[i] in H}
    pool=IDPool()
    d,c,t=[[pool.id((z,i)) for i in I] for z in 'dct']
    end=monotonic()+seconds
    hist=Counter()
    learned=set()
    options=None
    with Solver(name='g4') as sat:
        def card(ids,k,eq=True):
            f=CardEnc.equals if eq else CardEnc.atmost
            sat.append_formula(f(lits=ids,bound=k,vpool=pool,
                                 encoding=EncType.seqcounter).clauses)
        for i in heavy: sat.add_clause([d[i]])
        card(c,1); card(t,3)
        for i in I:
            sat.add_clause([-c[i],d[i]])
            sat.add_clause([-t[i],d[i]])
        for x in V:
            out=[i for i in I if E[i][0]==x]
            inc=[i for i in I if E[i][1]==x]
            card([d[i] for i in out],3+(x in B))
            card([d[i] for i in inc],3+(x in A))
            for ix in (out,inc):
                card([j for i in ix for j in (c[i],t[i])],1,False)
        # No base connectivity, A->B matching, or named path constraints.
        def all_sheets(key,ordinary,hit):
            if key in learned: return
            learned.add(key)
            common=list(ordinary)+[c[i] for i in hit]
            if not hit: sat.add_clause(common)
            for i in hit:
                sat.add_clause(common+[t[j] for j in hit if i!=j])

        while monotonic()<end:
            if not sat.solve():
                print("extra",extra,"UNSAT for the three-sheet family even allowing",
                      "nonstrong bases and nonmatching A->B arcs;",dict(hist),
                      "distinct learned obstructions",len(learned),flush=True)
                return
            m=set(sat.get_model())
            D=[i for i in I if d[i] in m]
            cy=next(i for i in I if c[i] in m)
            tr=[i for i in I if t[i] in m]
            assert len(D)==49 and len(tr)==3 and cy not in tr
            hist['models']+=1
            added=False
            sheets=[]
            for st in tr:
                dep=({cy}|set(tr))-{st}
                local=[(*E[i],i) for i in D if i not in dep]
                sheets.append((dep,local))
                net=network(14,local)
                for arc in local:
                    u,v,e=arc
                    if e not in heavy: continue
                    p=pack(net,local,arc)
                    if p is not None:
                        all_sheets(('path',e,p),[-d[i] for i in p-heavy],p|{e})
                        added=True
            if added: continue
            hist['pass_local_paths']+=1
            # Outside the chosen sheet becomes one undeletable vertex.
            for dep,local in sheets:
                ext=local+[(E[i][0],14,i) for i in dep]+[(14,E[i][1],i) for i in dep]
                for rev in (False,True):
                    bad,seen=missed(ext,lf,rf,rev)
                    for _ in range(min(8,bad.bit_count())):
                        b=bad&-bad
                        bad-=b
                        z=set(s14[b.bit_length()-1])
                        shore={x for x in V if x not in z and not seen[x]&b}
                        other=set(V)-z-shore
                        U,W=(shore,other) if rev else (other,shore)
                        crossing=[d[i] for i,(u,v) in enumerate(E) if u in U and v in W]
                        touch=[i for i,(u,v) in enumerate(E) if (u if rev else v) in shore]
                        all_sheets(('fold',rev,tuple(sorted(shore)),tuple(sorted(z))),
                                   crossing,touch)
                        added=True
            if added: continue
            hist['pass_fold']+=1

            if options is None:
                # Allocate individual transposition labels only if needed.
                f=[pool.id(('fixed',i)) for i in I]
                ts=[[pool.id(('swap',j,i)) for i in I] for j in range(3)]
                for row in ts: card(row,1)
                for i in I:
                    sat.add_clause([-t[i]]+[row[i] for row in ts])
                    for row in ts: sat.add_clause([-row[i],t[i]])
                    sat.add_clause([-f[i],d[i]])
                    sat.add_clause([-f[i],-c[i]])
                    sat.add_clause([-f[i],-t[i]])
                    sat.add_clause([-d[i],c[i],t[i],f[i]])
                    for j in (1,2):
                        sat.add_clause([-ts[j][i]]+ts[0][:i])
                flags=[f,c,*ts]
                options=[(14*a+u,14*p[a]+v,flags[j][i])
                         for i,(u,v) in enumerate(E) for a in range(3)
                         for j,p in enumerate(perms)]
                continue

            edges=[(x,y,h) for x,y,h in options if h in m]
            assert len(edges)==len({(x,y) for x,y,h in edges})==147
            for rev in (False,True):
                bad,seen=missed(edges,l42,r42,rev)
                for _ in range(min(12,bad.bit_count())):
                    b=bad&-bad
                    bad-=b
                    z=set(s42[b.bit_length()-1])
                    reach={x for x in range(42) if seen[x]&b}
                    rest=set(range(42))-z-reach
                    U,W=(rest,reach) if rev else (reach,rest)
                    clause={h for x,y,h in options if x in U and y in W}
                    assert not clause&m
                    sat.add_clause(list(clause))
                    added=True
            if added: continue
            hist['strong_lifts_checked']+=1
            net=network(42,edges)
            for arc in edges:
                x,y,h=arc
                if (x%14,y%14) not in H: continue
                p=pack(net,edges,arc)
                if p is not None:
                    sat.add_clause([-v for v in p|{h}])
                    added=True
            if added: continue

            cuts={}
            for arc in edges:
                reduced=[a for a in edges if a!=arc]
                bad=missed(reduced,l42,r42,False)[0]|missed(reduced,l42,r42,True)[0]
                assert bad
                cuts[arc[:2]]=s42[(bad&-bad).bit_length()-1]
            print("COUNTEREXAMPLE, extra",extra,"rows",
                  [sum(1<<E[i][1] for i in D if E[i][0]==x) for x in V],
                  "switches in order (012),(01),(12),(20)",
                  [E[next(i for i in I if row[i] in m)] for row in flags[1:]],
                  "passed original deletions",len(s42),"arc-deletion separators",cuts,
                  flush=True)
            return
        print("extra",extra,"TIME CAP, not an exclusion;",dict(hist),
              "learned obstructions",len(learned),flush=True)

for extra in [(9,3),(10,2)]:
    run(extra,130)
```
