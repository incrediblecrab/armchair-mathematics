```python
import itertools as I
import time, random
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import WCNF, IDPool
from pysat.examples.rc2 import RC2

word=(0,1,2,0,3,4)
core=((0,1),(0,2),(0,3),(0,4),(1,2),(3,4))
def edge(a,b):
    return min(a,b),max(a,b)

sym=[]
for k,d in I.product(range(6),(-1,1)):
    p=tuple((k+d*j)%6 for j in range(6))
    f=dict(zip(word,(word[j] for j in p)))
    if (all(f[x]==word[j] for x,j in zip(word,p)) and len(set(f.values()))==5
            and {edge(f[x],f[y]) for x,y in core}==set(core)):
        sym.append(p)
def canon(c):
    return min(tuple(c[i] for i in p) for p in sym)

def disk(c):
    B=sum(c)
    n=B+5
    g=nx.cycle_graph(B)
    g.add_edges_from((B+x,B+y) for x,y in core)
    pos=0
    for v,z in zip(word,c):
        g.add_edges_from((B+v,i%B) for i in range(pos,pos+z+1))
        pos+=z
    if g.number_of_edges()!=3*n-3-B or sum(nx.triangles(g).values())!=3*(2*n-2-B):
        return None
    cone=g.copy()
    cone.add_edges_from((i,n) for i in range(B))
    assert nx.check_planarity(cone)[0] and sum(nx.triangles(cone).values())==3*(2*(n+1)-4)
    return g

def exact_D(g):
    pool=IDPool()
    f=WCNF()
    X=lambda v,i:pool.id(('col',v,i))
    for v in g:
        f.append([X(v,i) for i in range(4)])
        for a,b in I.combinations(range(4),2):
            f.append([-X(v,a),-X(v,b)])
        for j in range(1,min(3,g.degree(v))+1):
            t=pool.id(('score',v,j))
            for sm in I.combinations(range(4),j-1):
                f.append([-t]+[X(u,i) for u in g[v] for i in range(4) if i not in sm])
            f.append([t],weight=1)
    with RC2(f) as s:
        m=set(s.compute())
        C=[next(i for i in range(4) if X(v,i) in m) for v in range(len(g))]
        S=[len({C[x] for x in g[v]}) for v in range(len(g))]
        assert s.cost==sum(max(0,min(3,g.degree(v))-S[v]) for v in g)
        return s.cost,''.join(map(str,C)),S

def search(g,vertices,limit):
    n=len(g)
    pairs=list(I.combinations(range(n),2))
    bit={e:1<<i for i,e in enumerate(pairs)}
    opts={v:[(sum(bit[e] for e in I.combinations(t,2)),t)
             for t in I.combinations(sorted(g[v]),min(3,g.degree(v)))] for v in vertices}
    fixed=0
    rows=[]
    for v,r in opts.items():
        if len(r)==1:
            fixed|=r[0][0]
        else:
            rows.append((v,tuple(k for k,t in r)))
    rows.sort(key=lambda t:(len(t[1]),t[0]))
    def unpack(m):
        while m:
            x=m&-m
            yield pairs[x.bit_length()-1]
            m^=x
    @lru_cache(maxsize=40000)
    def planar(m):
        H=nx.Graph()
        H.add_edges_from(unpack(m))
        return nx.check_planarity(H)[0]
    def reduced(m,row):
        adds={a&~m for a in row}
        if 0 in adds:
            return [0]
        out=[]
        for a in sorted(adds,key=lambda a:(a.bit_count(),a)):
            if not any((a&b)==b for b in out):
                out.append(a)
        return out
    def dfs(m,i):
        if time.monotonic()>=limit:
            raise TimeoutError
        if not planar(m):
            return
        if i==len(rows):
            return m
        for a in reduced(m,rows[i][1]):
            z=dfs(m|a,i+1)
            if z is not None:
                return z
    try:
        m=dfs(fixed,0)
        if m is None:
            return 'UNSAT',None
        W={v:next(t for a,t in r if (m&a)==a) for v,r in opts.items()}
        H=nx.empty_graph(n)
        for v,t in W.items():
            assert set(t)<=set(g[v]) and len(t)==min(3,g.degree(v))
            H.add_edges_from(I.combinations(t,2))
        assert nx.check_planarity(H)[0]
        return 'planar',W
    except TimeoutError:
        return 'unfinished',None
    finally:
        planar.cache_clear()

def full_sat(g,deadline):
    n=len(g)
    pool=IDPool(start_from=n*n+1)
    eid=lambda e:1+n*e[0]+e[1]
    rows=[]
    clauses=[]
    for v in range(n):
        row=[]
        for t in I.combinations(sorted(g[v]),min(3,g.degree(v))):
            a=pool.id()
            es=tuple(I.combinations(t,2))
            row.append((a,t,es))
            clauses.extend([-a,eid(e)] for e in es)
        clauses.append([a for a,_,_ in row])
        rows.append(row)
    rng=random.Random(816203)
    cuts=0
    with Solver(name='g4',bootstrap_with=clauses) as s:
        while time.monotonic()<deadline:
            H=nx.empty_graph(n)
            pref=[]
            for row in sorted(rows,key=lambda r:(len(r),rng.random())):
                for a,t,es in sorted(row,key=lambda o:(sum(not H.has_edge(*e) for e in o[2]),rng.random())):
                    new=[e for e in es if not H.has_edge(*e)]
                    H.add_edges_from(new)
                    if not new or nx.check_planarity(H)[0]:
                        pref.append(a)
                        break
                    H.remove_edges_from(new)
                else:
                    break
            if not s.solve(assumptions=pref):
                if not s.solve():
                    return 'UNSAT',None,cuts
            m=set(s.get_model())
            W=[next(t for a,t,_ in row if a in m) for row in rows]
            H=nx.empty_graph(n)
            for t in W:
                H.add_edges_from(I.combinations(t,2))
            if nx.check_planarity(H)[0]:
                return 'planar',W,cuts
            K=nx.algorithms.planarity.get_counterexample(H)
            s.add_clause([-eid(edge(x,y)) for x,y in K.edges])
            cuts+=1
    return 'unfinished',None,cuts

def run():
    start=time.monotonic()
    stop=start+249
    short=(4,3,4,4,4,2)
    g=disk(short)
    B=sum(short)
    st,W=search(g,range(B),time.monotonic()+7)
    print('outstanding contraction',short,'boundary-only',st,flush=True)
    if st=='planar':
        st,W,k=full_sat(g,min(stop,time.monotonic()+18))
        print('full SAT',st,'cuts',k,'W',W,flush=True)
    print('unrestricted D* on this contraction',exact_D(g),flush=True)

    per=defaultdict(Counter)
    neg=[]
    unknown=[]
    cases=sorted((c for c in I.product(range(5),repeat=6) if 4<=sum(c)<=22 and canon(c)==c),
                 key=lambda c:(sum(c),c))
    for c in cases:
        if time.monotonic()>=stop:
            print('PARTIAL next',c,flush=True)
            break
        g=disk(c)
        if g is None:
            continue
        n=len(g)
        st,W=search(g,range(sum(c)),min(stop,time.monotonic()+1.3))
        per[n][st]+=1
        if st=='UNSAT':
            neg.append(c)
            if len(neg)<=12:
                print('no planar union even on rim',n,c,'D*',exact_D(g),flush=True)
        elif st=='unfinished':
            unknown.append(c)
    print('boundary-only sweep, grouped by disk order:',{n:dict(s) for n,s in sorted(per.items())},
          'all negative parameters',neg,'unfinished',unknown,flush=True)
    if neg:
        c=min(neg,key=lambda c:(sum(c),c))
        g=disk(c)
        rim=list(range(sum(c)))
        needed=rim[:]
        for v in rim:
            sub=[x for x in needed if x!=v]
            st,_=search(g,sub,min(stop,time.monotonic()+3))
            if st=='UNSAT':
                needed=sub
        forced=[v for v in needed if g.degree(v)==3]
        print('smallest boundary obstruction in sweep:',c,'sufficient centers',needed,
              'forced',forced,'other center neighborhoods',
              {v:sorted(g[v]) for v in needed if v not in forced},flush=True)
    print('elapsed',round(time.monotonic()-start,1),flush=True)
run()
```
