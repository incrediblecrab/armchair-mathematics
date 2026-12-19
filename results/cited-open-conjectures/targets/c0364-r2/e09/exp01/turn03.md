```python
from itertools import product, combinations
from collections import Counter, defaultdict
from functools import lru_cache

def inspect(n):
    P=[(i,j) for i in range(n+1) for j in range(n+1-i)]
    interior=[(i,j) for i,j in P if i*j*(n-i-j)]
    ix={p:t for t,p in enumerate(interior)}
    V=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
    E={}
    row=[]
    for p in P:
        for i,(dx,dy) in enumerate(V[:3]):
            q=p[0]+dx,p[1]+dy
            x=p[0]+V[(i+1)%6][0],p[1]+V[(i+1)%6][1]
            y=p[0]+V[(i-1)%6][0],p[1]+V[(i-1)%6][1]
            if not (x in P and y in P and q in P): continue
            e=len(row); E[p,q]=E[q,p]=1<<e
            row.append(sum(1<<ix[t] for t in (p,q,x,y) if t in ix))
    paths=[[(t,0) for t in range(n+1)],[(n-t,t) for t in range(n+1)],[(0,n-t) for t in range(n+1)]]
    masks=range(1<<(n-1))
    bd=[[sum(E.get((p,(p[0]+x,p[1]+y)),0) for x,y in V) for p in path[1:-1]] for path in paths]
    assert all(v.bit_count()==2 for b in bd for v in b)
    start=[[sum([]) for m in masks] for i in range(3)]
    cod={}; largest={}; rev={}
    for m in masks:
        rev[m]=int(f'{m:0{n-1}b}'[::-1],2)
        cuts=[0]+[k for k in range(1,n) if m>>(k-1)&1]+[n]
        lengths=[b-a for a,b in zip(cuts,cuts[1:])]
        cod[m]=sum(k*(k-1)//2 for k in lengths)
        largest[m]=max(lengths)
        for i in range(3):
            s=0
            for j,e in enumerate(bd[i]):
                if not(m>>j&1): s|=e
            start[i][m]=s
    def canon(p):
        a,b,c=p; x,y,z=rev[a],rev[b],rev[c]
        return min((a,b,c),(b,c,a),(c,a,b),(z,y,x),(y,x,z),(x,z,y))
    # Propagate all local positive-balance consequences in parallel using bitsets
    # indexed by interior vertex. The smaller loop below uses only changed pairs.
    pair_map=defaultdict(list)
    for p in interior:
        edges=[E[p,(p[0]+dx,p[1]+dy)] for dx,dy in V]
        for j in range(6):
            a,b=edges[j],edges[(j+1)%6]
            c=edges[(j+3)%6]|edges[(j+4)%6]
            pair_map[a].append((b,c)); pair_map[b].append((a,c))
    @lru_cache(None)
    def closure(s):
        todo=s
        while todo:
            b=todo&-todo; todo-=b
            for a,c in pair_map[b]:
                if s&a:
                    new=c&~s; todo|=new; s|=new
        return s
    def dim2(s):
        piv={}
        while s:
            b=s&-s; s-=b
            v=row[b.bit_length()-1]
            while v:
                k=v.bit_length()
                if k not in piv:
                    piv[k]=v; break
                v^=piv[k]
        return len(ix)-len(piv)
    by=defaultdict(list)
    for m in masks: by[cod[m]].append(m)
    stats=Counter(); ex={}
    nom=len(ix)-3
    for a,b in product(masks,repeat=2):
        for c in by[nom-cod[a]-cod[b]]:
            p=(a,b,c)
            if p!=canon(p): continue
            s=closure(start[0][a]|start[1][b]|start[2][c])
            lost=any((v&s)==v and (m>>j&1) for i,m in enumerate(p) for j,v in enumerate(bd[i]))
            L=sorted(largest[m] for m in p)
            # If multiplicities on two sides sum to >n the corresponding
            # eigenspaces have a forced intersection (flagged separately).
            key=(lost, L[-1]+L[-2]>n,dim2(s))
            stats[key]+=1; ex.setdefault(key,p)
    print("rank",n,"patterns",sum(stats.values()),"(positive gap lost, large pair, mod2 dimension):",sorted(stats.items()))
    print("examples with no obvious boundary obstruction:",[(k,v) for k,v in sorted(ex.items()) if not any(k[:2])])
for n in (7,8): inspect(n)
```
