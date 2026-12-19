```python
from itertools import combinations, product
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver
import networkx as nx

# Project a heavy-arc witness onto layer sizes and the two endpoint light degrees.
# Coordinates: separator size, A in U, B in U, A in W, B in W.
profiles = [[] for _ in range(4)]
for a,b,c,d in product(range(5), repeat=4):
    s = 8-a-b-c-d
    if 0 <= s <= 3 and a+c <= 4 and b+d <= 4 and a+b <= 4 and c+d <= 4:
        profiles[s].append((s,a,b,c,d))
allowed = set()
for ss in product(range(4), repeat=3):
    if sum(ss) > 3:
        continue
    for z in product(*(profiles[s] for s in ss)):
        if not z[0][2] or not z[1][3]:
            continue
        U = [a+b for s,a,b,c,d in z]
        W = [c+d for s,a,b,c,d in z]
        # A nonexceptional B in U needs five slots outside the next W.
        # A nonexceptional A in W needs five slots outside the previous U.
        if any((z[j][2] > int(j == 0) and W[(j+1)%3] > 3) or
               (z[j][3] > int(j == 1) and U[(j-1)%3] > 3) for j in range(3)):
            continue
        for p,r in product(range(1,5), repeat=2):
            # Of the tail's five neighbors, only the exceptional head can be in W.
            # Dually, only the exceptional tail can be in U among the head's predecessors.
            if z[1][3] <= p <= 4-z[1][4] and z[0][2] <= r <= 4-z[0][1]:
                allowed.add((p,r))
print("necessary allowed (tail B-neighbors, head A-predecessors):", sorted(allowed), flush=True)

V = range(24)
ALL = (1<<24)-1
deletions = [sum(1<<v for v in s) for n in range(4) for s in combinations(V,n)]
assert len(deletions) == 2325
def tab(rows):
    t = []
    for j in range(3):
        q = [0]*256
        for m in range(1,256):
            b = m & -m
            q[m] = q[m-b] | rows[8*j+b.bit_length()-1]
        t.append(q)
    return t
def reach(t, seed, live, target=0):
    x = seed
    while not x & target:
        y = x | ((t[0][x&255] | t[1][(x>>8)&255] | t[2][x>>16]) & live)
        if x == y:
            break
        x = y
    return x
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def search(adjacent, seconds):
    end = monotonic()+seconds
    pool = IDPool()
    new = pool.id
    cnf = []
    E = {(8*j+i,8*((j+1)%3)+h):new() for j,i,h in product(range(3),range(8),range(8))}
    def exact8(xs,k,guard=()):
        for c in combinations(xs,k+1):
            cnf.append([*guard,*(-x for x in c)])
        for c in combinations(xs,len(xs)-k+1):
            cnf.append([*guard,*c])
    for j in range(3):
        src = list(range(8*j,8*j+8))
        dst = list(range(8*((j+1)%3),8*((j+1)%3)+8))
        for i,u in enumerate(src):
            exact8([E[u,v] for v in dst],4+int(i>=4))
        for h,v in enumerate(dst):
            exact8([E[u,v] for u in src],4+int(h<4))
        cnf.extend(CardEnc.equals([E[u,v] for u in src[:4] for v in dst[4:]],
                                  j+1,vpool=pool).clauses)
    heavy0 = ({(4,0),(4,1),(5,0),(6,2),(7,3)} if adjacent else
              {(4,1),(4,2),(5,0),(6,0),(7,3)})
    fixed = {}
    for i,h in product(range(8),repeat=2):
        hit = ((i<4 and h<4 and (i,h)!=(0,0)) or (i,h)==(0,4) or
               (i>=4 and h>=4 and (i,h)!=(4,4)) or (i,h) in heavy0)
        fixed[i,8+h] = hit
        cnf.append([E[i,8+h] if hit else -E[i,8+h]])
    # Residual freedom at layer 2: sort incoming columns within each degree class.
    for h in (16,17,18,20,21,22):
        eq = None
        for u in range(8,16):
            a,b = E[u,h],E[u,h+1]
            prefix = [] if eq is None else [-eq]
            cnf.append(prefix+[-a,b])
            f = new()
            cnf.extend([prefix+[-a,-b,f],prefix+[a,b,f]])
            eq = f

    ld = {}
    for j in range(3):
        for i in range(4):
            u,v = 8*j+4+i,8*((j+1)%3)+i
            for key,xs in [(('o',u),[E[u,8*((j+1)%3)+h] for h in range(4,8)]),
                           (('i',v),[E[8*j+h,v] for h in range(4)])]:
                ds = [new() for p in range(4)]
                ld[key] = ds
                cnf.append(ds)
                for p,l in enumerate(ds,1):
                    exact8(xs,p,[-l])

    flags = []
    full = new()
    for (u,v),edge in E.items():
        if u%8<4 or v%8>=4 or fixed.get((u,v)) is False:
            continue
        g = new()
        flags.append(g)
        cnf.extend([[-g,edge],[-full,-edge,g]])
        for p,r in product(range(1,5),repeat=2):
            if (p,r) not in allowed:
                cnf.append([-g,-ld['o',u][p-1],-ld['i',v][r-1]])
        U,W,S = ([new() for _ in V] for _ in range(3))
        cnf.extend([[-g,U[u]],[-g,W[v]]])
        for x in V:
            cnf.extend([[U[x],W[x],S[x]],[-U[x],-W[x]],[-S[x],-U[x]],[-S[x],-W[x]],
                        [-U[x],g],[-W[x],g]])
        cnf.extend([[-g]+c for c in CardEnc.atmost(S,3,vpool=pool).clauses])
        for j in range(3):
            for shore in (U,W):
                for c in combinations(shore[8*j:8*j+8],5):
                    cnf.append([-x for x in c])
        for (x,y),a in E.items():
            if (x,y) != (u,v) and fixed.get((x,y)) is not False:
                cnf.append([-U[x],-W[y]]+([] if (x,y) in fixed else [-a]))
    best = -1
    cuts = set()
    with Solver(name='g4', bootstrap_with=cnf) as sol:
        def run(assum,limit):
            timer = Timer(max(.01,limit),sol.interrupt)
            timer.daemon = True
            timer.start()
            try:
                return sol.solve_limited(assumptions=assum,expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sol.clear_interrupt()
        def checked(assum,deadline):
            nonlocal best
            while monotonic()<deadline:
                ans = run(assum,deadline-monotonic())
                if ans is not True:
                    return ans
                m = set(sol.get_model())
                rows = [0]*24
                rev = [0]*24
                for (u,v),a in E.items():
                    if a in m:
                        rows[u] |= 1<<v
                        rev[v] |= 1<<u
                tf,tr = tab(rows),tab(rev)
                discovered = set()
                for s in deletions:
                    live = ALL^s
                    root = live & -live
                    if reach(tf,root,live)==live and reach(tr,root,live)==live:
                        continue
                    G = nx.DiGraph()
                    G.add_nodes_from(bits(live))
                    G.add_edges_from((u,v) for u in bits(live) for v in bits(rows[u]&live))
                    for component in nx.strongly_connected_components(G):
                        c = sum(1<<x for x in component)
                        other = live^c
                        if not any(rows[x]&other for x in component):
                            discovered.add((c,other))
                        if not any(rev[x]&other for x in component):
                            discovered.add((other,c))
                    if len(discovered)>=8:
                        break
                if discovered:
                    assert not (discovered & cuts)
                    cuts.update(discovered)
                    for c,w in discovered:
                        sol.add_clause([a for (u,v),a in E.items() if c>>u&1 and w>>v&1])
                    continue
                cert = {}
                score = [0,0,0]
                for u,v in E:
                    if not rows[u]>>v&1:
                        continue
                    if u%8<4:
                        cert[u,v] = (1<<u,rows[u]^(1<<v))
                    elif v%8>=4:
                        s = rev[v]^(1<<u)
                        cert[u,v] = (ALL^s^(1<<v),s)
                    else:
                        rr = rows[:]
                        rr[u] ^= 1<<v
                        tt = tab(rr)
                        endpoints = (1<<u)|(1<<v)
                        for s in deletions:
                            if s & endpoints:
                                continue
                            c = reach(tt,1<<u,ALL^s,1<<v)
                            if not (c>>v&1):
                                cert[u,v] = (c,s)
                                score[u//8] += 1
                                break
                for (u,v),(c,s) in cert.items():
                    w = ALL^(c|s)
                    assert not c&s and s.bit_count()<=3
                    assert [(x,y) for x in bits(c) for y in bits(rows[x]&w)] == [(u,v)]
                if sum(score)>best:
                    best = sum(score)
                    masks = [[rows[8*j+i]>>(8*((j+1)%3)) for i in range(8)] for j in range(3)]
                    print("adjacent",adjacent,"verified",score,"/18; 2325/2325 strong; masks",masks,flush=True)
                    if best==18:
                        print("all cuts (tail,head,U-mask,S-mask)",[(u,v,*z) for (u,v),z in cert.items()],flush=True)
                return True
            return None
        ans = checked([full],min(end,monotonic()+18))
        print("adjacent",adjacent,"full feasibility",ans,flush=True)
        if ans is True:
            return
        ans = checked([-full],end)
        while ans is True and best<18 and monotonic()<end:
            target = best+1
            g = new()
            for c in CardEnc.atleast(flags,target,vpool=pool).clauses:
                sol.add_clause([-g]+c)
            ans = checked([-full,g],end)
            print("adjacent",adjacent,"target",target,"result",ans,"SCC cuts",len(cuts),flush=True)
        print("adjacent",adjacent,"best verified",best,flush=True)

for adjacent in (True,False):
    search(adjacent,130)
```
