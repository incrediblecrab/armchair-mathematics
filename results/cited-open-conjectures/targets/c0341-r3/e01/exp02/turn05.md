```python
from itertools import combinations, product, permutations
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Solver

def edge(u,v):
    u,v = sorted((u,v))
    return 6*(v-u-1)+u%6

def seed_certificate():
    L = (3,1,1,1,3,2, 2,2,2,2,2,2, 3,1,3,3,1,3)
    sets = [sum(1<<j for j in c) for c in combinations(range(5),2)]
    for perm in permutations(range(5)):
        img = {x:sum(1<<perm[j] for j in range(5) if x>>j&1) for x in sets}
        for a,b,c,d in product(sets,(3,17),sets,sets):
            A = [a,3,12,b,c,d,img[a],img[3],img[12]]
            good = True
            for i,j in product(range(6),range(1,4)):
                n = L[edge(i,i+j)]
                r = (A[i]&A[i+j]).bit_count()
                if (r>n//2 if n%2 else r<2-n//2):
                    good = False
                    break
            if good:
                print("seed terminal color sets, residues 0..5:",
                      [tuple(j+1 for j in range(5) if x>>j&1) for x in A[:6]],
                      "permutation after period:",tuple(t+1 for t in perm),flush=True)
                return
    raise AssertionError("no seed certificate")
seed_certificate()

def experiment(k,deadline):
    t0 = monotonic()
    N,H = 2*k,2*k+1
    # Mode 0: periodic diagonal. Other modes: open m. All m beyond
    # these have the same short-cycle obstructions as the periodic chain.
    cut = (3*k+3+5)//6
    ends = {0:5+3*k, **{m:6*m+2 for m in range(1,cut)}}
    pool = IDPool()
    V = lambda *key: pool.id(key)
    S = Solver(name="glucose4")
    add = S.add_clause
    def exactly(vs):
        add(vs)
        for a,b in combinations(vs,2): add([-a,-b])
    mode = {m:V("mode",m) for m in ends}
    exactly(list(mode.values()))
    def L(e,n): return V("L",e,n)
    def th(e,n): return V("th",e,n)
    def bad(e,lo,hi): return V("bad",e,lo,hi)
    for e in range(18):
        exactly([L(e,n) for n in range(1,N+1)])
        for n in range(1,N):
            us = [L(e,n)] + ([th(e,n-2)] if n>=3 else [])
            for u in us: add([-u,th(e,n)])
            add([-th(e,n)]+us)
        for lo in range(k+1):
            for hi in range(lo,k+1):
                us = [th(e,n) for n in (2*lo-1,2*(k-hi)-2) if n>=1]
                for u in us: add([-u,bad(e,lo,hi)])
                add([-bad(e,lo,hi)]+us)
    for e,n in ((edge(1,2),1),(edge(2,3),1),(edge(1,3),2)):
        add([L(e,n)])

    # Independent eligibility encoding. D(s,v,d) means reachable in
    # length <=d with parity d, using only terminals >=s. An odd closed
    # walk of length <=H exists iff there is a forbidden odd cycle.
    def D(s,v,d): return V("distance",s,v,d)
    def present(v): return V("present",v)
    for v in range(ends[0]+1):
        for m,end in ends.items():
            add([-mode[m], present(v) if v<=end else -present(v)])
    for s in range(6):
        end = s+3*k
        add([D(s,s,0)]); add([-D(s,s,H)])
        for v in range(s,end+1):
            a = (v-s+2)//3
            for d in range(a,H-a+1):
                if d+2<=H-a: add([-D(s,v,d),D(s,v,d+2)])
                for u in range(max(s,v-3),min(end,v+3)+1):
                    if v==u: continue
                    b = (u-s+2)//3
                    for n in range(1,min(N-1,H-d-b)+1):
                        add([-D(s,v,d),-present(max(u,v)),
                             -th(edge(u,v),n),D(s,u,d+n)])
        # Speed up propagation: two walks to the same vertex concatenate.
        for v in range(s,end+1):
            a = (v-s+2)//3
            for d in range(a,(H+1)//2):
                add([-D(s,v,d),-D(s,v,H-d)])

    # Four intersection sizes determine the eight triple atoms. For a
    # transition ABC -> BCD, condition on the four (B,C) classes.
    # Within each class A∩D attains every integer in its Frechet interval.
    states = []
    for x,y,z,t in product(range(k+1),repeat=4):
        atoms = (1-k+x+y+z-t,k-x-y+t,k-x-z+t,x-t,
                 k-y-z+t,y-t,z-t,t)
        if min(atoms)>=0: states.append(((x,y,z,t),atoms))
    starts = [p for p,((x,y,z,t),_) in enumerate(states) if x==z==0 and y>=k-1]
    assert len(starts)==2
    arcs = []
    for (x,y,z,t),atoms in states:
        out = []
        for q,((z2,b,c,h),_) in enumerate(states):
            if z2!=z: continue
            needs = (k-b-c+h,b-h,c-h,h)
            lo = sum(max(0,n-atoms[2*g]) for g,n in enumerate(needs))
            hi = sum(min(n,atoms[2*g+1]) for g,n in enumerate(needs))
            assert 0<=lo<=hi<=k
            out.append((q,lo,hi,b,c))
        arcs.append(out)
    def R(s,j,p): return V("R",s,j,p)
    for s in starts:
        add([R(s,0,s)])
        for _,lo,hi,b,c in arcs[s]:
            add([bad(edge(0,1),lo,hi),bad(edge(0,2),b,b),
                 bad(edge(0,3),c,c),V("left",s)])
        for j in range(6):
            z = 4+j
            e1,e2,e3 = [edge(z-d,z) for d in (3,2,1)]
            for q,((_,b,c,_),_) in enumerate(states):
                if j==5 and q not in starts: continue
                add([-V("gate",s,j,q),bad(e2,b,b),bad(e3,c,c),R(s,j+1,q)])
            for p in ([s] if not j else range(len(states))):
                for q,lo,hi,_,_ in arcs[p]:
                    if j==5 and q not in starts: continue
                    add([-R(s,j,p),bad(e1,lo,hi),V("gate",s,j,q)])
        for q in range(len(states)): add([-R(s,5,q),V("right",s)])
        add([-mode[0],-R(s,6,s)])
    for m in range(1,cut):
        for seq in product(starts,repeat=m):
            add([-mode[m],-V("left",seq[0]),-V("right",seq[-1])]
                +[-R(s,6,q) for s,q in zip(seq,seq[1:])])

    print("k",k,"states",len(states),"compressed arcs",sum(map(len,arcs)),
          "variables",pool.top,"clauses",S.nof_clauses(),flush=True)
    for m in ends:
        stop = min(deadline,monotonic()+65)
        ans = None
        while ans is None and monotonic()<stop:
            S.conf_budget(12000)
            ans = S.solve_limited(assumptions=[mode[m]])
        print("k",k,"diagonal" if not m else f"open m={m}",
              {False:"UNSAT: all eligible templates have an integral witness",
               True:"SAT: integral witness missing",None:"inconclusive"}[ans],
              "elapsed",round(monotonic()-t0,2),flush=True)
        if ans:
            model = set(S.get_model())
            print("template:",tuple(next(n for n in range(1,N+1) if L(e,n) in model)
                                    for e in range(18)),flush=True)
        if monotonic()>=deadline: break
    S.delete()

start = monotonic()
experiment(6,start+263)
if monotonic()-start<140:
    experiment(7,start+263)
```
