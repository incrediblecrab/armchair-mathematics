```python
import itertools as it, time
from collections import Counter
import networkx as nx
import numpy as np
from scipy.sparse.csgraph import shortest_path
from pysat.solvers import Solver

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
L = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
def edge(u,v): return ix[tuple(sorted((u,v)))]
def boundary(p): return sum(1<<edge(u,v) for u,v in zip(p,p[1:]+p[:1]))
F = [p for p in it.combinations(range(12),3) if all(G.has_edge(u,v) for u,v in it.combinations(p,2))]
B = list(map(boundary,F))
D = nx.Graph()
for i,j in it.combinations(range(20),2):
    if B[i]&B[j]: D.add_edge(i,j)
def seam(i,j):
    p = nx.shortest_path(D,i,j)
    return sum(B[u]&B[v] for u,v in zip(p,p[1:]))
cs = set()
def cyc(p,t):
    for v in G[p[-1]]:
        w = t+L[edge(v,p[-1])]
        if w>7: continue
        if v==p[0] and len(p)>=3 and w%2:
            assert w==7
            cs.add(boundary(p))
        elif v>p[0] and v not in p: cyc(p+[v],w)
for v in G: cyc([v],0)
short = sorted(cs,key=lambda c:(c.bit_count(),c))
sf = [i for i in range(20) if B[i] in cs]
cases = [(f,(seam(*f),)) for f in it.combinations(range(20),2) if not B[f[0]]&B[f[1]]]
cases += [(f,(seam(f[0],f[2]),seam(f[1],f[2]))) for f in it.combinations(sf,3)
          if len(set().union(*(set(F[i]) for i in f)))==9]

def small(h,limit):
    ans = []
    def visit(m,forbid,left,rem):
        if not rem:
            if all(any(m & c == 1<<i for c in h) for i in range(30) if m>>i&1):
                ans.append(m)
            return
        if not left: return
        used = cnt = 0
        best,n = 0,31
        for c in rem:
            free = c & ~forbid
            if not free: return
            if not used & free:
                used |= free
                cnt += 1
                if cnt>left: return
            if free.bit_count()<n: best,n=free,free.bit_count()
        while best:
            b=best&-best
            visit(m|b,forbid,left-1,[c for c in rem if not c&b])
            forbid |= b
            best ^= b
    visit(0,0,limit,h)
    assert len(set(ans))==len(ans)
    return sorted(ans,key=lambda m:(m.bit_count(),m))

class Color:
    def __init__(self,n,edges,cyclic):
        self.edges,self.cyclic = edges,cyclic
        self.s = Solver(name='g4')
        add = self.s.add_clause
        self.flags = list(range(7*n+1,7*n+31))
        N=self.flags[-1]
        def var():
            nonlocal N
            N+=1
            return N
        self.x=x=[[1+7*v+c for c in range(7)] for v in range(n)]
        for row in x:
            if cyclic:
                add(row)
                for a,b in it.combinations(row,2): add([-a,-b])
            else:
                for t in it.combinations(row,4): add([-z for z in t])
                for t in it.combinations(row,5): add(list(t))
        if cyclic: add([x[0][0]])
        else:
            for c in range(7): add([x[0][c] if c<3 else -x[0][c]])
            for c in range(6):
                eq=var()
                add([eq])
                for row in x:
                    a,b=row[c:c+2]
                    add([-eq,a,-b])
                    z=var()
                    add([-eq,a,b,z])
                    add([-eq,-a,-b,z])
                    eq=z
        for u,v,i in edges:
            l=L[i]
            if cyclic:
                for extra in (0,1):
                    ll=l+2*extra
                    if ll>=6: continue
                    dif=sorted({(2*j-ll)%7 for j in range(ll+1)})
                    for a,b in ((u,v),(v,u)):
                        for c in range(7):
                            add(([] if extra else [-self.flags[i]])+
                                [-x[a][c]]+[x[b][(c+j)%7] for j in dif])
            else:
                ys=[]
                for a,b in zip(x[u],x[v]):
                    y=var()
                    ys.append(y)
                    add([-a,-b if l%2 else b,y])
                for extra in (0,1):
                    for t in it.combinations(ys,l//2+extra+1) if l//2+extra<3 else ():
                        add(([] if extra else [-self.flags[i]])+[-z for z in t])
    def test(self,m,budget):
        self.s.conf_budget(budget)
        ok=self.s.solve_limited(assumptions=[v for i,v in enumerate(self.flags) if not m>>i&1])
        if ok is not True: return ok,None
        model=set(self.s.get_model())
        if self.cyclic:
            positions=[next(c for c,v in enumerate(row) if v in model) for row in self.x]
            colors=[sum(1<<((c+j)%7) for j in (0,2,4)) for c in positions]
        else:
            colors=[sum(1<<c for c,v in enumerate(row) if v in model) for row in self.x]
        assert all(c.bit_count()==3 for c in colors)
        for u,v,i in self.edges:
            l=L[i]+2*((m>>i)&1)
            r=(colors[u]&colors[v]).bit_count()
            assert (r if l%2 else 3-r)<=l//2
        return True,colors

baseedges=[(u,v,i) for i,(u,v) in enumerate(E)]
base=Color(12,baseedges,False)
base_cache={}
for d in (2,4):
    st=time.monotonic()
    stats,ogs,sizes=Counter(),Counter(),Counter()
    bad,ex=[],None
    facecount=0
    for faces,seams in cases:
        if 2**len(seams)!=d: continue
        h=[c for c in short if not any((c&s).bit_count()%2 for s in seams)]
        masks=small(h,7)
        if not masks: continue
        flips=[sum(((s>>i)&1)<<j for j,s in enumerate(seams)) for i in range(30)]
        le=[(u+12*t,v+12*(t^flips[i]),i) for u,v,i in baseedges for t in range(d)]
        core=nx.Graph((u,v) for u,v,i in le)
        assert nx.is_connected(core) and nx.check_planarity(core)[0]
        n=12*d
        U,V,I=np.array(le,dtype=int).T
        ll=np.array(L)
        parity=ll[I]%2
        a=np.r_[U,U+n]
        b=np.r_[V+n*parity,V+n*(1-parity)]
        solvers={}
        for m in masks:
            lens=ll+2*((m>>np.arange(30))&1)
            mat=np.zeros((2*n,2*n))
            mat[a,b]=mat[b,a]=np.tile(lens[I],2)
            dist=shortest_path(mat,directed=False,method='FW')
            og=int(dist[np.arange(n),np.arange(n)+n].min())
            assert og>=9
            ogs[og]+=1
            sizes[m.bit_count()]+=1
            if m not in base_cache: base_cache[m]=base.test(m,160)[0]
            bc=base_cache[m]
            if bc is True:
                stats['base (7:3) pullback']+=1
                continue
            for cycflag,budget in ((True,450),(False,1000)):
                if cycflag not in solvers: solvers[cycflag]=Color(n,le,cycflag)
                ok,col=solvers[cycflag].test(m,budget)
                if ok:
                    stats['lift C7' if cycflag else 'lift (7:3)']+=1
                    if ex is None: ex=(faces,flips,m,og,col)
                    break
            else:
                stats['unresolved']+=1
                if len(bad)<16: bad.append((faces,m))
        facecount+=1
        for sol in solvers.values(): sol.s.delete()
        if time.monotonic()-st>119: break
    print('sheets',d,'nonempty face choices completed',facecount,'repair sizes',sorted(sizes.items()),
          'lift odd girths',sorted(ogs.items()),'color certificates',dict(stats),
          'seconds',round(time.monotonic()-st,1),flush=True)
    print('unresolved examples (faces,repair bitmask)',bad,flush=True)
    print('first direct lift certificate (faces,edge flips,repair bitmask,odd girth,terminal 7-color masks)',ex,flush=True)
```
