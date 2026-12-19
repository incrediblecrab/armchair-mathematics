```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

# Four-vertex dominating Q. Mark a private winning robber x3 separately
# from the hole, at exact distance d from it in G - N[{0,1}].
# Test all private-triple switches, then all two-Q-cop relocations that
# simultaneously send cop 3 onto x3 after the switch omitting 2.
def test(Q, h, d, deadline):
    E = set(tuple(sorted(e)) for e in Q)
    near = lambda x,y: x == y or tuple(sorted((x,y))) in E
    releases = [(u,v) for u,v in combinations(range(4),2)
                if (near(0,u) and near(1,v)) or (near(0,v) and near(1,u))]
    hole = list(range(4,4+h))
    tail = list(range(4+h,4+h+d))
    root = (tail or hole[:1])[-1]
    k = 4+h+d
    private = [k,k+1,k+2,root]
    exits = list(range(k+3,k+3+len(releases)))
    n = k+3+len(releases)
    edges = list(combinations(range(n),2))
    eid = {e:i+1 for i,e in enumerate(edges)}
    def e(i,j):
        return eid[min(i,j),max(i,j)]
    cls = []
    def pin(i,j,v):
        cls.append([e(i,j) if v else -e(i,j)])
    for i,j in combinations(range(4),2):
        pin(i,j,(i,j) in E)
    for i,j in combinations(range(h),2):
        pin(hole[i],hole[j],j-i in (1,h-1))
    for x in hole+tail:
        for i in (0,1):
            pin(x,i,False)
    chain = [hole[0]]+tail
    for i,j in combinations(range(len(chain)),2):
        pin(chain[i],chain[j],j==i+1)
    for x in tail[1:]:
        for y in hole[1:]:
            pin(x,y,False)
    for i,x in enumerate(private):
        for j in range(4):
            pin(x,j,i==j)
        if i!=3:
            pin(x,root,True)
    # Requiring distinct new names is lossless for these necessary tests:
    # coincident witnesses can be represented by adjacent true twins.
    # An induced P6 cannot use both members of such a twin pair.
    for x,(u,v) in zip(exits,releases):
        pin(x,private[2],True)
        for y in (u,v,root):
            pin(x,y,False)
    for x in range(4,n):
        cls.append([e(x,i) for i in range(4)])
    # Exact distance, including possible shortcuts through fresh replies.
    nv=len(edges)
    if d:
        B={}
        for t in range(d):
            for x in range(4,n):
                nv+=1
                B[t,x]=nv
        for x in hole:
            cls.append([B[0,x]])
        cls.append([-B[d-1,root]])
        for t in range(1,d):
            for x in range(4,n):
                cls.append([-B[t-1,x],B[t,x]])
                for y in range(4,n):
                    if x!=y:
                        cls.append([-B[t-1,x],-e(x,y),e(y,0),e(y,1),B[t,y]])
    seen=set()
    models=0
    with Solver(name='g4',bootstrap_with=cls) as S:
        while monotonic()<deadline:
            S.conf_budget(3000)
            res=S.solve_limited()
            if res is None:
                continue
            if not res:
                return "UNSAT",models,len(seen),None
            models+=1
            pos={v for v in S.get_model() if v>0}
            adj=[0]*n
            for (i,j),idx in eid.items():
                if idx in pos:
                    adj[i]|=1<<j
                    adj[j]|=1<<i
            paths=[]
            def extend(p,remaining):
                nxt=adj[p[-1]]&remaining
                while nxt:
                    b=nxt&-nxt
                    nxt-=b
                    j=b.bit_length()-1
                    if len(p)==5:
                        if p[0]<j:
                            paths.append(p+(j,))
                    else:
                        extend(p+(j,),remaining&~adj[p[-1]])
            for i in range(n):
                extend((i,),((1<<n)-1)^(1<<i))
            if not paths:
                if d:
                    reached=set(hole)
                    for step in range(1,d+1):
                        reached |= {x for x in range(4,n) if not adj[x]&3
                                    and any(adj[x]>>y&1 for y in reached)}
                        assert (root in reached)==(step==d)
                return "SAT",models,len(seen),tuple(adj)
            for p in paths:
                assert p not in seen
                seen.add(p)
                S.add_clause([(-1 if j==i+1 else 1)*e(p[i],p[j])
                              for i,j in combinations(range(6),2)])
    return "UNKNOWN",models,len(seen),None

shapes={
    "independent shores 02|13": [(0,1),(0,3),(2,1),(2,3)],
    "clique":list(combinations(range(4),2)),
    "star centered at anchor 0":[(0,1),(0,2),(0,3)],
    "diamond, missing 02":[e for e in combinations(range(4),2) if e!=(0,2)],
}
end=monotonic()+274
for d in (4,3,2,1,0):
    for name,Q in shapes.items():
        results=[]
        for h in (4,5,6):
            if monotonic()>=end:
                break
            status,m,c,adj=test(Q,h,d,min(end,monotonic()+5))
            results.append((h,status,m,c))
            if adj and name=="clique" and h==6:
                print("clique C6 local witness, d =",d,"adjacency rows =",adj,flush=True)
        if results:
            print("root distance",d,name,
                  "(hole order, result, models, forbidden paths)",results,flush=True)
```
