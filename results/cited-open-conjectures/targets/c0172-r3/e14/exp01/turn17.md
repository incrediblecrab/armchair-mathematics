```python
from itertools import product, permutations, combinations
from functools import lru_cache
from operator import or_
from functools import reduce
from pysat.solvers import Solver

def sat(m): return 15 if m.bit_count() >= 3 else m
S=[(u,r,a,b) for u,r in product(range(4),repeat=2)
   for a in range(16) if sat(a)==a and a>>r&1
   for b in range(16) if sat(b)==b and b>>u&1]
ix={s:i for i,s in enumerate(S)}
n=len(S)
def bits(js): return sum(1<<j for j in js)
def indices(z):
    while z:
        h=z&-z
        yield h.bit_length()-1
        z-=h
D=tuple(bits(j for j,(v,t,c,d) in enumerate(S)
             if u==v and r==t and not(c&~a or d&~b)) for u,r,a,b in S)
col=[bits(i for i,s in enumerate(S) if s[0]==h) for h in range(4)]
g=[[ix[u,r,sat(a|m),b] for u,r,a,b in S] for m in range(16)]
per=[]
for p in permutations(range(4)):
    m=[sum(1<<p[j] for j in range(4) if z>>j&1) for z in range(16)]
    per.append([ix[p[u],p[r],m[a],m[b]] for u,r,a,b in S])
rep=[i for i in range(n) if min(p[i] for p in per)==i]
owner={p[i]:(i,j) for i in rep for j,p in enumerate(per)}
def lift(rows):
    return tuple(bits(per[j][h] for h in indices(rows[i])) for i,j in map(owner.get,range(n)))
def step(s,core):
    u,r,a,b=s
    if not core:
        for x,y,c,d in step((r,u,b,a),True):yield y,x,d,c
    else:
        for t in range(4):
            if sat(a|1<<t)==15:yield t,r,1<<u|1<<r,sat(b|1<<t)
C,R=[[[ix[t] for t in step(s,core)] for s in S] for core in (True,False)]
def pre(H,T):return tuple(reduce(or_,(T[j] for j in js),0) for js in H)
leaf=[pre(C,D)]
for _ in range(5):leaf.append(pre(R,leaf[-1]))
assert leaf[4]==leaf[5]

@lru_cache(maxsize=24000)
def credit(z,m,down):
    if not m and not down:return z
    out=0
    for i in indices(z):
        j=g[m][i];out |= D[j] if down else 1<<j
    return out

# A leaf is a number of rim advances; a cell is (type, child sides in order).
# Cell type (i,j) puts x on the forward i..j arc and y on the other arc.
def neighbors(kind,k,weak):
    if kind=='O':return []
    if kind=='S':return [set(range(3) if weak else range(k))]
    p,q=kind
    A=set(range(p,q+1)); B=set(range(q,k))|set(range(p+1))
    if not weak:return [A,B]
    if (p,q)==(0,k-1):return [{p,q},{p,q}]
    t=next(i for i in (p,q) if 0<i<k-1)
    if t==p:return [{t,t+1},{t-1,t}]
    return [{t-1,t},{t,t+1}]

@lru_cache(None)
def relation(tree,weak):
    if isinstance(tree,int):return leaf[min(tree,4)]
    kind,children=tree
    sides=[relation(v,weak) for v in children];k=len(sides)+1
    N=neighbors(kind,k,weak)
    @lru_cache(maxsize=18000)
    def apply(j,z,c):
        if not z:return 0
        T=sides[j]
        return reduce(or_,(T[i] for i in indices(z)),0)&col[c]
    rows={}
    for i in rep:
        out=0
        for tail in product(range(4),repeat=k-1):
            c=(S[i][0],)+tail
            seen=[reduce(or_,(1<<c[j] for j in U),0) for U in N]
            for hc in product(range(4),repeat=len(N)):
                if any(sat(z|(1<<hc[1-h] if len(N)==2 else 0))!=15 for h,z in enumerate(seen)):continue
                gifts=[0]*k
                for h,U in enumerate(N):
                    for j in U:gifts[j]|=1<<hc[h]
                gifts[0]|=1<<c[-1];gifts[-1]|=1<<c[0]  # real parent edge only
                z=1<<g[gifts[0]][i]
                for j in range(k-1):
                    z=apply(j,z,c[j+1])
                    if not z:break
                    z=credit(z,gifts[j+1],j==k-2)
                out|=z
        rows[i]=out
    return lift(rows)

def graph(tree):
    runs=[];cells=[]
    def walk(t):
        s=len(runs)
        if isinstance(t,int):
            runs.append(t);return
        kind,kids=t;corners=[s]
        for c in kids:walk(c);corners.append(len(runs))
        cells.append((kind,corners))
    walk(tree);k=len(runs);N=[set() for _ in range(k+1)]
    def edge(v,w):
        assert v!=w
        N[v].add(w);N[w].add(v)
    for i in range(k):edge(i,i+1)
    for kind,cc in cells:
        edge(cc[0],cc[-1]);hub=[]
        for U in neighbors(kind,len(cc),False):
            x=len(N);N.append(set());hub.append(x)
            for i in U:edge(x,cc[i])
        if len(hub)==2:edge(*hub)
    h=len(N);m=sum(runs);N.extend(set() for _ in range(m+1))
    for j in range(m):edge(h+j,h+j+1)
    pos=0
    for i,t in enumerate(runs):
        for j in range(t+1):edge(i,h+pos+j)
        pos+=t
    edge(k,h+m)
    return N,(0,h),(k,h+m)

def audit(tree):
    exact=relation(tree,False); weak=relation(tree,True)
    N,st,en=graph(tree)
    assert all(not w&~e for w,e in zip(weak,exact))
    bad=[1<<x|1<<y for x,y in combinations(range(4),2)]
    def lit(v,c):return 4*v+c+1
    base=[]
    for v in range(len(N)):
        base.append([lit(v,c) for c in range(4)])
        base.extend([-lit(v,c),-lit(v,d)] for c,d in combinations(range(4),2))
    hits=misses=0
    for i in rep:
        u,r,a,b=S[i]
        extras={st[0]:a,st[1]:b}
        clauses=list(base)+[[lit(st[0],u)],[lit(st[1],r)]]
        selects={};aux=4*len(N)
        for v,U in enumerate(N):
            for m in bad:
                if extras.get(v,0)&~m:continue
                clause=[lit(t,c) for t in U for c in range(4) if not m>>c&1]
                if v in en:
                    aux+=1;selects[v,m]=aux;clause.append(-aux)
                clauses.append(clause)
        with Solver(name='g4',bootstrap_with=clauses) as so:
            for j,(v,t,c,d) in enumerate(S):
                pins=[lit(en[0],v),lit(en[1],t)]
                for h,need in zip(en,(c,d)):
                    pins.extend(selects[h,m] for m in bad if need&~m and (h,m) in selects)
                ok=so.solve(assumptions=pins)
                assert ok==bool(exact[i]>>j&1),(tree,i,j,ok)
                hits+=ok;misses+=not ok
    return (len(N),hits,misses,sum(weak[i].bit_count() for i in rep),
            sum(x.bit_count() for x in exact),sum(x.bit_count() for x in weak))

cases=[
    ((0,2),(0,0,0)),                            # same rim vertex at both cuts
    ((0,2),(0,1,3)),
    ((1,3),(2,0,1,0)),                          # neither shared endpoint on parent edge
    ((0,3),(1,0,2)),                            # both shared endpoints on real parent edge
    ('O',(((0,2),(0,1,1)),((1,3),(1,0,2)))),
    ((0,2),(('S',(0,1)),1,('O',(0,2)))),
    ((1,3),(2,((0,2),(0,1,0)),('S',(1,0)),0)),
]
for t in cases:
    print("tree",t,"vertices, SAT yes/no (27x400), weak yes, labeled exact/weak memberships:",
          audit(t),flush=True)
```

