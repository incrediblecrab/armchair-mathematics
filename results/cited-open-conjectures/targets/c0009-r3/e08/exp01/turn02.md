```python
import tempfile, pathlib, json, importlib.util, time, collections, random

work = pathlib.Path(tempfile.mkdtemp(prefix="p8c4-maxdeg-"))
module = work / "search.py"
module.write_text(r'''
from itertools import combinations
from functools import lru_cache
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

class Search:
    # The anchors and the outsiders are two chains in NATURAL order.
    # Neither their interleaving nor any potentially blue anchor edge is fixed.
    def __init__(self, d, n=24, density=True, solver="cadical195"):
        self.d, self.n, self.m = d, n, d+1
        m = self.m
        self.nv = 1
        self.cnf = [[1]]
        def new():
            self.nv += 1
            return self.nv
        self.new = new
        def add(*cl):
            if 1 not in cl:
                self.cnf.append([l for l in cl if l != -1])
        self.add = add
        def AND(a,b):
            if a == 1 or a == b or b == -1: return b
            if b == 1 or a == -1: return a
            z = new()
            add(-z,a); add(-z,b); add(z,-a,-b)
            return z

        self.E = E = [[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            E[i][j] = E[j][i] = new()
        self.lt = lt = [[-1]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            x = new() if i<m<=j else 1
            lt[i][j],lt[j][i] = x,-x
        for i in range(m):
            for j in range(m,n):
                if i: add(-lt[i][j],lt[i-1][j])
                if j+1<n: add(-lt[i][j],lt[i][j+1])
        self.gap = {(x,g): AND(lt[g-1][x] if g else 1,
                               lt[x][g] if g<m else 1)
                    for x in range(m,n) for g in range(m+1)}

        # h[k,p,q]: a red k-vertex traversal starting p,q and then
        # recursively stepping to the strict interior of its current edge.
        h = {(k,p,q): new() for k in range(3,8)
             for p in range(n) for q in range(n) if p!=q}
        inward = [[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            inward[i][j] = inward[j][i] = new()
        for a,b,c in combinations(range(n),3):
            # For a mixed triple choose the two same-chain vertices i<j.
            if a<m<=b:
                i,j,x=b,c,a
            else:
                i,j,x=a,b,c
            cases=[(x,i,j,lt[x][i]),(i,x,j,AND(lt[i][x],lt[x][j])),
                   (i,j,x,lt[j][x])]
            for p,t,q,guard in cases:
                if guard == -1: continue
                # A blue perimeter exists iff some pair has common blue
                # neighbors both inside and outside its open interval.
                for s,y,u,sign in ((p,t,q,1),(p,q,t,-1),(t,p,q,-1)):
                    add(-guard,-E[s][y],-E[y][u],sign*inward[s][u])
                for s,u in ((p,q),(q,p)):
                    for k in range(3,9):
                        prev = -E[u][t] if k==3 else h[k-1,u,t]
                        end = -1 if k==8 else h[k,s,u]
                        add(-guard,E[s][u],-prev,end)

        def atmost(lits,k):
            f=CardEnc.atmost(lits,bound=k,top_id=self.nv,encoding=EncType.seqcounter)
            self.nv=max(self.nv,f.nv)
            self.cnf.extend(f.clauses)
        for i in range(n):
            if n-1>d: atmost([E[i][j] for j in range(n) if i!=j],d)
        if density and n==24:
            # At least 153 blue edges: sum over vertices of (d-deg_blue)
            # is at most D. Unary flags need only be implied by red counts.
            D=24*d-306
            redmin=23-d
            excess=[]
            for i in range(n):
                with ITotalizer(lits=[-E[i][j] for j in range(n) if i!=j],
                                ubound=min(22,redmin+D),top_id=self.nv) as tot:
                    self.nv=tot.top_id
                    self.cnf.extend(tot.cnf.clauses)
                    excess.extend(tot.rhs[redmin:redmin+D])
                    if len(tot.rhs)>redmin+D: add(-tot.rhs[redmin+D])
            atmost(excess,D)
        self.s = Solver(name=solver,bootstrap_with=self.cnf)
        self.selectors = {}

    def assumptions(self, r):
        w,c=r['word'],r['cut']
        assert len(w)==self.d
        m,n=self.m,self.n
        anchor=lambda i:(i-c)%m
        v=anchor(0)
        blue=self.E
        fixed=[blue[v][anchor(i)] for i in range(1,m)]
        fixed.extend(-blue[v][x] for x in range(m,n))
        fixed.extend(-blue[anchor(i)][anchor(j)] for i,j in combinations(range(1,m),2)
                     if (w[i-1],w[j-1])!=('U','W'))
        # Conditional gap clauses; don't accidentally impose a previous
        # branch's placement filter on the next branch.
        key=w,c
        if key not in self.selectors:
            b=self.new()
            self.selectors[key]=b
            opts=set(map(tuple,r['options']))
            for g in range(m+1):
                pre=(c+g-1)%m
                p=(g,'prefix') in opts
                s=(g,'suffix') in opts
                for x in range(m,n):
                    G=self.gap[x,g]
                    if not (p or s):
                        self.s.add_clause([-b,-G])
                    elif p!=s:
                        for i in range(1,m):
                            if (i<=pre)!=p:
                                self.s.add_clause([-b,-G,-blue[x][anchor(i)]])
        return fixed+[self.selectors[key]]

    def solve(self,r,budget):
        A=self.assumptions(r)
        self.s.conf_budget(budget)
        result=self.s.solve_limited(assumptions=A)
        if result is not True: return result,None
        pos=set(l for l in self.s.get_model() if l>0)
        def val(l):
            return (abs(l) in pos)==(l>0)
        order=sorted(range(self.n),key=lambda j:sum(val(self.lt[i][j])
                          for i in range(self.n) if i!=j))
        assert all(val(self.lt[i][j]) for i,j in combinations(order,2))
        edges=[(i,j) for i,j in combinations(range(self.n),2)
                    if val(self.E[order[i]][order[j]])]
        return True,edges

def verify(n,edges):
    blue=set(map(tuple,edges))
    ordinary=reflected=perimeter=0
    for s in combinations(range(n),8):
        a,b,c,d,e,f,g,h=s
        ordinary+=blue.isdisjoint(((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
        reflected+=blue.isdisjoint(((a,h),(a,g),(b,g),(b,f),(c,f),(c,e),(d,e)))
    for a,b,c,d in combinations(range(n),4):
        perimeter+=all(edge in blue for edge in ((a,b),(b,c),(c,d),(a,d)))
    return ordinary,reflected,perimeter

def mirror(r):
    w,c=r['word'],r['cut']
    return w[::-1].translate(str.maketrans('UW','WU')),(1-c)%(len(w)+1)
def reps(rows):
    bykey={(r['word'],r['cut']):r for r in rows}
    assert all(mirror(r) in bykey for r in rows)
    return [r for key,r in bykey.items() if key<=mirror(r)]
''')
spec=importlib.util.spec_from_file_location('search',module)
s=importlib.util.module_from_spec(spec); spec.loader.exec_module(s)
records=json.loads(pathlib.Path('/tmp/p8c4-anchor-gjbn9ms_.json').read_text())
rs=s.reps(records)
print("module:",module,"reflection representatives by degree:",
      collections.Counter(len(r['word']) for r in rs),flush=True)

# Sanity check the entire symbolic-order model on a small induced graph.
# A satisfying small model is NOT a K24 candidate.
for d in (14,13):
    rows=[r for r in rs if len(r['word'])==d]
    small=s.Search(d,n=d+3,density=False)
    r=rows[0]
    status,edges=small.solve(r,20000)
    print("two-outsider check:",d,r['word'],r['cut'],status,
          s.verify(d+3,edges) if status else None,flush=True)
    if status: assert s.verify(d+3,edges)==(0,0,0)
    small.s.delete()

start=time.monotonic()
for d in (14,13):
    S=s.Search(d)
    rows=[r for r in rs if len(r['word'])==d]
    rows.sort(key=lambda r:(len(r['options']),r['cut'],r['word']))
    sample=[rows[i*(len(rows)-1)//5] for i in range(6)]
    print("full CNF before branch assumptions:",d,S.nv,len(S.cnf),flush=True)
    for r in sample:
        t=time.monotonic()
        result,edges=S.solve(r,1200)
        print(d,r['word'],r['cut'],len(r['options']),result,
              round(time.monotonic()-t,3),flush=True)
        if result:
            counts=s.verify(24,edges)
            print("BLUE EDGES",edges,"ordinary, reflected, perimeter:",counts,flush=True)
            assert counts==(0,0,0)
            break
    S.s.delete()
    if result: break
print("elapsed:",round(time.monotonic()-start,2))
```
