```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

# Seek one twist-independent coloring certificate for the already scanned gluings.
H=nx.Graph()
H.add_nodes_from(range(16))
P={}
def chain(u,v,l):
    p=[u]+list(range(len(H),len(H)+l-1))+[v]
    nx.add_path(H,p)
    P[u,v]=p
    P[v,u]=p[::-1]
F=[]
def face(*vs):
    f=sum((P[u,v][:-1] for u,v in zip(vs,vs[1:]+vs[:1])),[])
    assert len(f)==len(set(f))==13
    F.append(f)
for i in range(4): chain(i,(i+1)%4,1)
for w in range(2):
    x=w+2
    a,b,y,c,d,z=range(4+6*w,10+6*w)
    for u,v,l in [(x,a,1),(x,b,1),(y,a,1),(y,b,1),(a,b,11),(y,c,1),
                  (y,d,1),(z,c,1),(z,d,1),(c,d,11),(z,w,7)]: chain(u,v,l)
    face(x,a,b);face(y,a,b);face(y,c,d);face(z,c,d)
    face(w,(w+1)%4,x,a,y,c,z); face(w,(w-1)%4,x,b,y,d,z)
def edge(u,v): return (min(u,v),max(u,v))
inc=defaultdict(list)
for i,f in enumerate(F):
    for u,v in zip(f,f[1:]+f[:1]): inc[edge(u,v)].append(i)
E=sorted(e for e,(i,j) in inc.items() if set(F[i])&set(F[j])==set(e))
assert len(E)==20
def around(f,u,v):
    a=f.index(u)
    d=-1 if f[(a+1)%13]==v else 1
    return [f[(a+d*k)%13] for k in range(12)]
def disk(e):
    i,j=inc[e];u,v=e
    rim=around(F[i],u,v)+around(F[j],v,u)
    assert len(set(rim))==24
    order=rim+sorted(set(H)-set(rim)); ix={v:i for i,v in enumerate(order)}
    g=nx.Graph()
    g.add_nodes_from(range(68))
    g.add_edges_from((ix[u],ix[v]) for u,v in H.edges if edge(u,v)!=e)
    return g

def reduce_disk(g):
    g=g.copy()
    ops=[]
    while True:
        anchors={v for v in g if v<24 or g.degree(v)!=2}
        paths=[]
        for u in sorted(anchors):
            for v in sorted(g[u]):
                p=[u,v]
                while p[-1] not in anchors:
                    a,b=p[-2:]
                    p.append(next(z for z in g[b] if z!=a))
                if len(p)-1>=10: paths.append(p)
        if paths:
            p=min(paths,key=lambda p:(-len(p),p))
            g.remove_nodes_from(p[1:-1])
            ops.append(("path",p))
            continue
        interior=sorted(v for v in g if v>=24)
        if not interior: break
        leaves=[v for v in interior if g.degree(v)<=1]
        if leaves:
            v=leaves[0]
            ops.append(("leaf",(v,list(g[v]))))
            g.remove_node(v)
            continue
        folds=[(u>=24,u,v) for v in interior for u in g
               if v!=u and set(g[v])<=set(g[u])]
        if folds:
            _,u,v=min(folds)
            ops.append(("fold",(v,u)))
            g.remove_node(v)
            continue
        break
    return g,ops

def reverse(ops,c):
    c=dict(c)
    for typ,obj in reversed(ops):
        if typ=="fold":
            v,u=obj
            c[v]=c[u]
        elif typ=="leaf":
            v,n=obj
            c[v]=(c[n[0]]+1)%11 if n else 0
        else:
            p=obj;l=len(p)-1
            j=next(j for j in range(l+1) if (c[p[0]]+2*j-l)%11==c[p[-1]])
            for i,v in enumerate(p[1:-1],1):
                c[v]=(c[p[0]]+2*min(j,i)-i)%11
    return c

def sat_extend(g,c):
    def lit(v,a): return 1+11*v+a%11
    cnf=[[lit(v,a)] for v,a in c.items()]
    for v in g:
        cnf.append([lit(v,a) for a in range(11)])
        cnf.extend([-lit(v,a),-lit(v,b)] for a,b in combinations(range(11),2))
    for u,v in g.edges:
        for a in range(11):
            cnf.extend([[-lit(u,a),lit(v,a-1),lit(v,a+1)],
                        [-lit(v,a),lit(u,a-1),lit(u,a+1)]])
    with Solver(name="g4",bootstrap_with=cnf) as s:
        if not s.solve():return None
        m=set(s.get_model())
    return {v:next(a for a in range(11) if lit(v,a) in m) for v in g}

good={}
summ=Counter()
for e in E:
    D=disk(e)
    R,ops=reduce_disk(D)
    chords=sorted(edge(u,v) for u,v in R.edges if max(u,v)<24 and (u-v)%24 not in (1,23))
    info=tuple(sorted(Counter((typ if typ!="path" else "path"+str(len(obj)-1))
                              for typ,obj in ops).items()))
    summ[len(R),tuple(sorted(min(v-u,24+u-v) for u,v in chords)),info]+=1
    good[e]=set()
    for mark in range(24):
        # Walk on C11: 23 positive steps and one negative, hence closed.
        c={i:(i-2*(i>mark))%11 for i in range(24)}
        if any((c[u]-c[v])%11 not in (1,10) for u,v in chords):continue
        if len(R)!=24:
            c=sat_extend(R,c)
            if c is None:continue
        col=reverse(ops,c)
        assert set(col)==set(D) and all((col[u]-col[v])%11 in (1,10) for u,v in D.edges)
        good[e].add(mark)
    print(e,"remaining",len(R),"chords",chords,"operations",info,"good marks",len(good[e]))
print("reduction types",summ)
counts=Counter()
for e in E:
    for h in E:
        for s in range(24):
            for d in (1,-1):
                # Edge m=(m,m+1) maps to edge s+d*m+[d=-1]*(-1).
                count=sum((s+d*m-(d==-1))%24 in good[h] for m in good[e])
                counts[count]+=1
print("number of common marked walks : ordered gluings",sorted(counts.items()))
```
