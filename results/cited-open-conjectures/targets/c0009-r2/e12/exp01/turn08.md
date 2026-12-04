```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Solver

# Seven-vertex remainder: batch the anchor reconstructions by their exact
# rank budget. At e=190+s the three nonnegative costs (left boundary,
# right boundary, red-edge excess) sum to 2s. Reversal exchanges the first
# two, so each sorted allocation needs only one orientation. In particular,
# e=191 has just four allocations. Do NOT also restrict the anchor to the
# left half: that would spend the same reversal symmetry twice.
start = monotonic()
n = 32

class CNF:
    def __init__(self):
        self.top = 1
        self.cl = [[1]]
    def var(self):
        self.top += 1
        return self.top
    def add(self, *ls):
        q = set(ls)
        if 1 not in q and not any(-x in q for x in q):
            self.cl.append(sorted(q - {-1}))
    def both(self, x, y):
        v = self.var()
        self.add(-v,x); self.add(-v,y); self.add(v,-x,-y)
        return v
    def sums(self, ls, bound):
        # rhs[k] is forced true if the sum exceeds k. Only negative
        # assumptions on these outputs will be used to bound the sum.
        with ITotalizer(lits=ls,ubound=bound,top_id=self.top) as t:
            self.top = max(self.top,t.top_id)
            self.cl.extend(t.cnf.clauses)
            return list(t.rhs)

def build(B):
    c = CNF()
    E = [[-1]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        E[i][j] = E[j][i] = c.var()
    for i,j,k in combinations(range(n),3):
        c.add(-E[i][j],-E[j][k],-E[i][k])

    def degrees(ls):
        if len(ls)==1: return [1,ls[0]]
        m=len(ls)//2
        a,b=degrees(ls[:m]),degrees(ls[m:])
        v=[1]+[c.var() for _ in range(min(14,len(ls)))]
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                if 0<i+j<len(v): c.add(-x,-y,v[i+j])
                if i+j+1<len(v):
                    c.add(a[i+1] if i+1<len(a) else -1,
                          b[j+1] if j+1<len(b) else -1,-v[i+j+1])
        return v

    D=[degrees([E[i][j] for j in range(n) if j!=i]) for i in range(n)]
    for d in D: c.add(-d[14])
    for i,j in combinations(range(n),2): c.add(-D[i][13],-D[j][13],-E[i][j])
    anchor=[c.var() for _ in range(n)]
    for i,a in enumerate(anchor):
        c.add(-a,D[i][13])
        c.add(-a,*(c.both(E[i][j],D[j][12]) for j in range(n) if j!=i))
    c.add(*anchor)
    hs=c.sums([d[13] for d in D],13)
    c.add(-hs[13])

    L,R={},{}
    costs=[[],[],[]]
    def at(v,k):
        return 1 if k<=1 else v[k] if k<len(v) else -1
    def update(v,old,opp,b):
        c.add(-old,v); c.add(b,-opp,v)
        c.add(-v,old,-b); c.add(-v,old,opp)
    for d in range(n):
        for i in range(n-d):
            j=i+d
            h=min(d+1,13)
            l=[1,1]+[c.var() for _ in range(2,h+1)]
            r=[1,1]+[c.var() for _ in range(2,h+1)]
            L[i,j],R[i,j]=l,r
            if i==0: costs[0].extend(-l[k] for k in range(2,h+1))
            if j==31: costs[1].extend(-r[k] for k in range(2,h+1))
            if not d: continue
            x,y,b=R[i,j-1],L[i+1,j],E[i][j]
            for k in range(2,min(14,d+1)+1):
                update(at(l,k),at(y,k),at(x,k-1),b)
                update(at(r,k),at(x,k),at(y,k-1),b)
                if k<=h:
                    c.add(-at(l,k),at(l,k-1)); c.add(-at(r,k),at(r,k-1))
            # On red ij, |x-y|>=t+1 consumes the t-th unit at ij.
            previous=1
            for t in range(1,min(B+1,min(d,13)-2)+1):
                u=c.var() if t<=B else -1
                if t<=B:
                    costs[2].append(u); c.add(-u,previous); c.add(-u,-b)
                for k in range(t+2,min(d,13)+1):
                    c.add(b,-at(x,k),at(y,k-t),u)
                    c.add(b,-at(y,k),at(x,k-t),u)
                previous=u

    sums=[c.sums(ls,B) for ls in costs]
    # The unique full-length greatest-first path on a prefix of length m
    # uses precisely its edges with endpoint sum m-1 or m-2. A blue edge
    # with endpoint sum <=11 therefore spoils TWO short prefix ranks.
    for mirror in (0,1):
        for i,j in combinations(range(13),2):
            a,b=(31-i,31-j) if mirror else (i,j)
            for k in (i+j+1,i+j+2):
                if k<=13:
                    full=R[32-k,31][k] if mirror else L[0,k-1][k]
                    c.add(-E[a][b],-full)
            if i+j<=12: c.add(sums[mirror][0],-E[a][b])
            if i+j<=11: c.add(sums[mirror][1],-E[a][b])
    return c,E,sums

def certify(E,m):
    ed=lambda i,j:int(E[i][j] in m)
    mask=sum(ed(i,j)<<k for k,(i,j) in enumerate(combinations(range(n),2)))
    L=[[1]*n for _ in range(n)]; R=[[1]*n for _ in range(n)]
    ex=0
    for d in range(1,n):
        for i in range(n-d):
            j=i+d; x,y=R[i][j-1],L[i+1][j]
            if ed(i,j): L[i][j],R[i][j]=y,x
            else:
                L[i][j],R[i][j]=max(y,x+1),max(x,y+1)
                ex+=max(0,abs(x-y)-1)
    cost=(sum(min(j+1,13)-L[0][j] for j in range(n)),
          sum(min(n-i,13)-R[i][31] for i in range(n)),ex)
    ranks=(max(map(max,L)),max(map(max,R)))
    triangles=sum(ed(i,j)*ed(j,k)*ed(i,k) for i,j,k in combinations(range(n),3))
    assert max(ranks)<=13 and triangles==0 and sum(cost)==2*(mask.bit_count()-190)
    deg=[sum(ed(i,j) for j in range(n)) for i in range(n)]
    u,v=next((i,j) for i in range(n) for j in range(n)
             if deg[i]==13 and deg[j]==12 and ed(i,j))
    T=[i for i in range(n) if not ed(u,i) and not ed(v,i)]
    assert len(T)==7
    print("COUNTEREXAMPLE mask",hex(mask),"blue edges",mask.bit_count(),
          "maximum greatest-/least-first ranks",ranks,"blue triangles",triangles,
          "actual costs",cost,"anchor",(u,v),"T",T,flush=True)
    return cost

for B in (2,4,6):
    if monotonic()-start>235: break
    c,E,sums=build(B)
    cases=[(l,r,B-l-r) for l in range(B//2+1) for r in range(l,B-l+1)]
    # Tight boundaries first. A refutation with componentwise upper bounds
    # is also a refutation of every coloring with that exact allocation.
    cases.sort(key=lambda t:(t[0]+t[1],t))
    active=cases[:]; done=[]; slices=Counter(); hit=False
    print("seven-case e <=",190+B//2,"allocations",cases,"variables",c.top,
          "clauses",len(c.cl),flush=True)
    with Solver(name="cadical195",bootstrap_with=c.cl) as sol:
        while active and monotonic()-start<246:
            pending=[]
            for case in active:
                if monotonic()-start>=246:
                    pending.append(case); continue
                ass=[-s[k] for s,k in zip(sums,case)]
                sol.conf_budget(7000)
                res=sol.solve_limited(assumptions=ass)
                slices[case]+=1
                if res is False:
                    done.append(case)
                    sol.add_clause([-x for x in ass])
                    print("UNSAT",case,"slices",slices[case],"elapsed",
                          round(monotonic()-start,1),flush=True)
                elif res is True:
                    actual=certify(E,set(sol.get_model()))
                    assert all(x<=y for x,y in zip(actual,case))
                    hit=True; break
                else:
                    pending.append(case)
            if hit: break
            active=pending
            if active and sum(slices.values())%12<max(1,len(active)):
                print("pending",[(a,slices[a]) for a in active],"elapsed",
                      round(monotonic()-start,1),flush=True)
        print("budget",B,"exhausted",sorted(done),"unresolved",
              active if not hit else "witness found","solver stats",sol.accum_stats(),flush=True)
    if active or hit: break
```
