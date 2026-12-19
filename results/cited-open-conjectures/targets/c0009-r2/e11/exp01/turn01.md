```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="reflective66-"))
driver = r'''
from itertools import combinations
from pathlib import Path
from threading import Timer
from time import monotonic
import gzip
from pysat.card import ITotalizer
from pysat.solvers import Glucose4

N = 27
vertices = range(N)
pairs = list(combinations(vertices, 2))
E = {p: k for k, p in enumerate(pairs, 1)}
def edge(i, j):
    return E[min(i,j), max(i,j)]

T = 352
class Formula:
    def __init__(self):
        self.top = T
        self.cl = [[T]]
    def var(self):
        self.top += 1
        return self.top
    def add(self, *lits):
        if T not in lits:
            self.cl.append([x for x in lits if x != -T])
    def copy(self):
        f = Formula()
        f.top, f.cl = self.top, self.cl.copy()
        return f

def threshold(row, k):
    return row[k] if k < len(row) else -T

def exact_count(f, xs):
    if len(xs) == 1:
        return [T, xs[0]]
    m = len(xs)//2
    a, b = exact_count(f,xs[:m]), exact_count(f,xs[m:])
    c = [T] + [f.var() for _ in xs]
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            if i+j:
                f.add(-u, -v, c[i+j])
            if i+j < len(xs):
                f.add(threshold(a,i+1), threshold(b,j+1), -c[i+j+1])
    return c

def disj_and(f, z, a, b, c):
    # z iff a or (b and c)
    f.add(-a,z)
    f.add(-b,-c,z)
    f.add(-z,a,b)
    f.add(-z,a,c)

def base(d):
    f = Formula()
    slack = []
    ranks = {}
    def r(side,i,j,k):
        if k <= 1:
            return T
        if k > min(5,j-i+1):
            return -T
        return ranks[side,i,j,k]

    for span in range(1,N):
        for i in range(N-span):
            j = i+span
            e = edge(i,j)
            for s in (0,1):
                for k in range(2,min(5,span+1)+1):
                    ranks[s,i,j,k] = f.var()
            for k in range(2,min(6,span+1)+1):
                disj_and(f,r(0,i,j,k),r(0,i+1,j,k),-e,r(1,i,j-1,k-1))
                disj_and(f,r(1,i,j,k),r(1,i,j-1,k),-e,r(0,i+1,j,k-1))
            for h in range(1,min(3,span-2)+1):
                z = f.var()
                slack.append(z)
                for t in range(1,min(5,span)-h):
                    x = lambda k: r(1,i,j-1,k)
                    y = lambda k: r(0,i+1,j,k)
                    f.add(e,-x(t+h+1),y(t+1),z)
                    f.add(e,-y(t+h+1),x(t+1),z)
    for j in vertices:
        for k in range(2,min(5,j+1)+1):
            slack.append(-r(0,0,j,k))
        for k in range(2,min(5,N-j)+1):
            slack.append(-r(1,j,N-1,k))

    # A blue perimeter splits at opposite vertices into two clockwise
    # paths of exactly three edges on complementary open arcs.
    two, three = {}, {}
    for dist in range(2,N):
        for i in vertices:
            j = (i+dist)%N
            two[i,j] = f.var()
            for h in range(1,dist):
                k = (i+h)%N
                f.add(-edge(i,k),-edge(k,j),two[i,j])
            if dist >= 3:
                three[i,j] = f.var()
                for h in range(2,dist):
                    k = (i+h)%N
                    f.add(-two[i,k],-edge(k,j),three[i,j])
                for h in range(1,dist-1):
                    k = (i+h)%N
                    f.add(-edge(i,k),-two[k,j],three[i,j])
    for i,j in pairs:
        if (i,j) in three and (j,i) in three:
            f.add(-three[i,j],-three[j,i])

    q = N-1-d
    deg = []
    for i in vertices:
        row = exact_count(f,[-edge(i,j) for j in vertices if j != i])
        deg.append(row)
        f.add(row[q])
        slack.extend(row[q+1:])
    # Rank slack = 2(e_blue-253); total degree deficit = 27d-2e_blue.
    budget = N*d-506
    with ITotalizer(lits=slack,ubound=budget,top_id=f.top) as tot:
        f.top = max(f.top,tot.top_id)
        f.cl.extend(tot.cnf.clauses)
        f.add(-tot.rhs[budget])
    return f, deg

def marked(base_formula, deg, d, v):
    f = base_formula.copy()
    f.add(-deg[v][N-d])   # red degree exactly 26-d
    order = [(v+i)%N for i in range(1,N)]
    label = {}
    for u in order:
        e = edge(u,v)
        lab = [f.var() for _ in range(4)]
        label[u] = lab
        f.add(-e,*lab)
        for x in lab:
            f.add(-x,e)
        for x,y in combinations(lab,2):
            f.add(-x,-y)

    for t,u in enumerate(order):
        for h in range(4):
            support = []
            for p in order[:t]:
                e = edge(p,u)
                for k in range(h,4):
                    f.add(-label[p][k],-label[u][h],-e)
                if h:
                    w = f.var()
                    f.add(-w,label[p][h-1])
                    f.add(-w,e)
                    support.append(w)
            if h:
                f.add(-label[u][h],*support)

    # Prefix counts implement the clique caps. A high label in the
    # prefix and a low label in the suffix also form one red clique.
    pref = [[[T] for _ in range(4)]]
    for u in order:
        nxt = []
        for h in range(4):
            old = pref[-1][h]
            x = label[u][h]
            cur = [T]+[f.var() for _ in range(min(5,len(old)))]
            for k in range(1,len(cur)):
                disj_and(f,cur[k],threshold(old,k),x,old[k-1])
            f.add(-threshold(old,5),-x)
            nxt.append(cur)
        pref.append(nxt)
    for last in pref[-1]:
        f.add(last[5 if d==20 else 4])
    for row in pref[1:-1]:
        for lo,hi in combinations(range(4),2):
            for k in range(1,len(row[hi])):
                f.add(-pref[-1][lo][5],-row[hi][k],threshold(row[lo],k))
                f.add(-row[hi][k],threshold(row[lo],k-1))
    return f

def recount(model):
    positive = set(x for x in model if x>0)
    blue = {p for p in pairs if E[p] in positive}
    def b(x,y):
        return (min(x,y),max(x,y)) in blue
    hits = [0,0,0]
    count = 0
    for s in combinations(vertices,6):
        count += 1
        for h,idx in enumerate(((0,5,1,4,2,3),(5,0,4,1,3,2))):
            hits[h] += all(not b(s[i],s[j]) for i,j in zip(idx,idx[1:]))
        hits[2] += all(b(s[i],s[(i+1)%6]) for i in range(6))
    mask = sum(1<<(E[p]-1) for p in blue)
    print("CANDIDATE",hex(mask),"blue edges",len(blue),
          "subsets",count,"hits (least,greatest,perimeter)",hits,flush=True)
    assert count==296010 and hits==[0,0,0]
    return mask

def run(work, d, v, f, seconds):
    tag = f"d{d}-v{v}"
    with Glucose4(bootstrap_with=f.cl,with_proof=True) as solver:
        clock = Timer(seconds, solver.interrupt)
        clock.start()
        start = monotonic()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            clock.cancel()
            clock.join()
        print(tag,{True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
              "conflicts",solver.accum_stats()["conflicts"],
              "seconds",round(monotonic()-start,2),flush=True)
        if ans is True:
            mask = recount(solver.get_model())
            (work/(tag+".mask")).write_text(hex(mask)+"\n")
        elif ans is False:
            with gzip.open(work/(tag+".cnf.gz"),"wt") as out:
                out.write(f"p cnf {f.top} {len(f.cl)}\n")
                for c in f.cl:
                    out.write(" ".join(map(str,c))+" 0\n")
            proof = solver.get_proof()
            with gzip.open(work/(tag+".drup.gz"),"wt") as out:
                for line in proof:
                    out.write(line+"\n")
                if not proof or proof[-1].strip() != "0":
                    out.write("0\n")
            print(tag,"refutation retained",len(proof),"trace lines",flush=True)
        return ans
'''
(work/"experiment.py").write_text(driver)
print("artifact directory:",work,flush=True)
exec(compile(driver,str(work/"experiment.py"),"exec"))
cores = {d:base(d) for d in (19,20)}
for d,(f,deg) in cores.items():
    print("core",d,"variables",f.top,"clauses",len(f.cl),flush=True)
results = {}
for v in (0,13,1,12,2,11,3,10,4,9,5,8,6,7):
    for d in (19,20):
        f = marked(*cores[d],d,v)
        result = run(work,d,v,f,6)
        results[d,v] = result
        if result is True:
            break
    if result is True:
        break
print("UNSAT branches:",[k for k,x in results.items() if x is False])
print("unresolved branches:",[k for k,x in results.items() if x is None])
```
