```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

# Continue the 16-three-contact gap, now at all remaining nonwrapping
# positions up to reflection. Strengthen the full search using the
# saturated neighborhood levels; do not identify rotations of the red order.
start = monotonic()
deadline = start + 245

def run(a, stop):
    b = a+17
    block = list(range(a,b+1))
    E = list(range(b+1,40))+list(range(a))
    pairs = [(c,d) for c,d in combinations(E,2)
             if a != 11 or (c,d) <= (39-d,39-c)]
    pool, f = IDPool(), []
    def v(*k): return pool.id(k)
    def x(i,j): return v("e",min(i,j),max(i,j))
    def card(lits,k,lo=False,guard=()):
        ls = list(lits)
        if (lo and k<=0) or (not lo and k>=len(ls)): return
        if (lo and k>len(ls)) or (not lo and k<0):
            f.append(list(guard))
            return
        op = CardEnc.atleast if lo else CardEnc.atmost
        enc = op(lits=ls,bound=k,vpool=pool,encoding=EncType.seqcounter)
        f.extend(list(guard)+cl for cl in enc.clauses)

    V = {i:v("V",i) for i in block}
    f += [[-V[a]],[V[b]],[x(a,b)]]
    card([V[i] for i in block],9)
    card([V[i] for i in block],9,True)
    for i in block[1:-1]:
        f += [[-V[i],x(a,i)],[V[i],-x(a,i)],
              [V[i],x(b,i)],[-V[i],-x(b,i)]]
    for i,j in combinations(block,2):
        f += [[-x(i,j),-V[i]],[-x(i,j),V[j]]]
    for k in range(2,18): card([V[i] for i in block[:k]],k//2)
    for q in E:
        if q<a:
            f.append([x(q,b)])
            for i in block[:-1]:
                f.append([V[i]]+[-V[j] for j in range(i+1,b)]+[x(q,i)])
        else:
            f.append([x(q,a)])
            for i in block[1:]:
                f.append([-V[i]]+[V[j] for j in range(a+1,i)]+[x(q,i)])

    # C,D are named in the cyclic exterior order E, not necessarily
    # their linear order. Every exterior vertex sees at least one block
    # vertex in each of the two K9s (otherwise a red K10).
    C = {q:v("C",q) for q in E}
    D = {q:v("D",q) for q in E}
    S = {q:v("selected",q) for q in E}
    for tags in (C,D):
        f.append(list(tags.values()))
        card(tags.values(),1)
    for k,q in enumerate(E):
        f += [[-C[q],S[q]],[-D[q],S[q]],[-S[q],C[q],D[q]],[-C[q],-D[q]]]
        for i in block: f.append([-S[q],x(q,i)])
        for p in E[:k]:
            f += [[-C[q],-D[p]],[-C[q],-x(p,q)],[-D[p],-x(p,q)],
                  [-C[p],-D[q],x(p,q)]]

    # In N(C), D is followed by the block. Each blue matching edge
    # U->V completes a D,U,V path, filling rank 2 with all nine U's
    # and rank 3 with all nine V's. Hence all exterior neighbors of C
    # have rank 1 and form a red clique. In N(D) reverse the argument.
    # This also justifies the directional unit implications above:
    # an exterior neighbor before C sees a block vertex before it in
    # N(C), so it could not have rank 1; symmetrically for D.
    for q in E:
        for i,j in combinations([p for p in E if p!=q],2):
            f.append([-S[q],-x(q,i),-x(q,j),-x(i,j)])

    # N(A) contains the nine V's before C,D, filling rank 1.
    # N(B) contains C,D before the nine U's, filling rank 3.
    # Thus for either flank its exterior neighbors have only two
    # ranks available. This includes neighbors on the opposite wing.
    for z in (a,b):
        levels = [[v("rank",z,p,r) for p in E] for r in (0,1)]
        for ls in levels: card(ls,9)
        for k,p in enumerate(E):
            l,h = levels[0][k],levels[1][k]
            f += [[-x(z,p),l,h],[-l,x(z,p)],[-h,x(z,p)],[-l,-h]]
            for j in range(k):
                f += [[-x(E[j],p),-levels[1][j],-x(z,p)],
                      [-x(E[j],p),-l,-x(z,E[j])]]

    # A two-edge exterior path cannot start or end at a universal
    # anchor. At the other end use a blue contact in the appropriate
    # class and its matching partner to close the five-perimeter.
    for i,j,k in combinations(E,3):
        for q in (i,k):
            f.append([-S[q],-x(i,j),-x(j,k)])

    hi = {i:v("high",i) for i in [a,b]+E}
    for q in E: f.append([-hi[q],S[q]])
    card(hi.values(),2,True)
    debt = []
    for i in range(40):
        r = [-x(i,j) for j in range(40) if i!=j]
        card(r,14,True)
        with ITotalizer(lits=r,ubound=22,top_id=pool.top) as t:
            f.extend(t.cnf.clauses)
            pool.top = t.top_id
            f.append([-t.rhs[22]])
            debt.extend(t.rhs[14:22])
            if i in (a,b): f.append([-t.rhs[15]])
            if i in E: f.append([-S[i],-t.rhs[15]])
            if i in hi: f.append([-hi[i],-t.rhs[14]])
    card(debt,8)

    for i,j,k in combinations(range(40),3):
        f += [[-x(i,j),-x(j,k),v("two",i,k)],
              [-v("two",i,j),-v("two",j,k),-x(i,k)]]
    for h in range(1,10):
        for i in range(40-h):
            for j in range(i+h,40):
                for o in (0,1):
                    head = [] if h==9 else [v("alt",o,h,i,j)]
                    if h<9 and j-i>h:
                        l,r = (i,j-1) if o==0 else (i+1,j)
                        f.append([-v("alt",o,h,l,r)]+head)
                    body = [x(i,j)]
                    if h>1:
                        l,r = (i+1,j) if o==0 else (i,j-1)
                        body.append(-v("alt",1-o,h-1,l,r))
                    f.append(body+head)

    def certify(model):
        yes = {p for p in model if p>0}
        rows = [sum(1<<j for j in range(40) if i!=j and x(i,j) in yes)
                for i in range(40)]
        def blue(i,j): return (rows[i]>>j)&1
        @lru_cache(None)
        def paths(i,j,h,o):
            if j-i<h or blue(i,j): return 0
            if h==1: return 1
            if not o: return sum(paths(k,j,h-1,1) for k in range(i+1,j))
            return sum(paths(i,k,h-1,0) for k in range(i+1,j))
        I,R = [sum(paths(i,j,9,o) for i,j in combinations(range(40),2))
               for o in (0,1)]
        cycles = sum(all(blue(q[h-1],q[h]) for h in range(5))
                     for q in combinations(range(40),5))
        print("full blue rows",rows,"independent (I,R,C)",(I,R,cycles),flush=True)
        assert (I,R,cycles)==(0,0,0)
        raise SystemExit

    def flank_impossible(c,d):
        return (a-sum(q<a for q in (c,d))<6 or
                22-a-sum(q>b for q in (c,d))<6)
    elementary = {p for p in pairs if flank_impossible(*p)}
    todo = set(pairs)-elementary
    with Solver(name="g4",bootstrap_with=f) as s:
        def solve(assumptions,budget):
            s.conf_budget(budget)
            ans = s.solve_limited(assumptions=assumptions)
            if ans is True: certify(s.get_model())
            return ans
        # A single UNSAT earlier-anchor assumption covers every later D.
        for c in E:
            group = {p for p in todo if p[0]==c}
            if group and monotonic()<stop and solve([C[c]],350) is False:
                todo -= group
        for budget in (100,450,1800,7000,18000):
            for c,d in sorted(todo,key=lambda p:(E.index(p[1])-E.index(p[0]),p)):
                if monotonic()>=stop: break
                if solve([C[c],D[d]],budget) is False:
                    todo.remove((c,d))
            if not todo or monotonic()>=stop: break
    print("flanks",a,b,"representatives",len(pairs),
          "flank degree excluded",len(elementary),
          "full SAT excluded",len(pairs)-len(elementary)-len(todo),
          "unresolved",len(todo),flush=True)
    if todo:
        print("unresolved physical D by cyclic-earlier C:",
              {c:sorted(d for q,d in todo if q==c)
               for c in E if any(q==c for q,d in todo)},flush=True)
    return len(todo)

remaining = []
for a in range(7,12):
    stop = monotonic()+(deadline-monotonic())/(12-a)
    remaining.append(run(a,stop))
print("unresolved totals for left=7..11:",remaining)
```
