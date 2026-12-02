```python
import itertools as it
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="shore415_"))
src = r'''
import itertools as it
from collections import Counter
import networkx as nx

def trees():
    types = {}
    for n in range(1, 9):
        graphs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
        for g in graphs:
            # Three components counting isolates; for a nontrivial component m+f <= 9.
            if n > 1 and n-1 + sum(d == 1 for _,d in g.degree()) > 9:
                continue
            col = dict(nx.single_source_shortest_path_length(g, 0))
            for flip in range(2):
                c = {v: (col[v]+flip)%2 for v in g}
                def root(v,p):
                    return str(c[v])+"("+''.join(sorted(root(w,v) for w in g[v] if w != p))+")"
                key = (n,min(root(v,-1) for v in g))
                if key in types:
                    continue
                x,y = [sorted(v for v in g if c[v]==i) for i in range(2)]
                e = tuple(sorted((x.index(u),y.index(v)) for u in x for v in g[u]))
                types[key] = (len(x),len(y),e)
    return [types[k] for k in sorted(types)]

def forests():
    for pieces in it.combinations_with_replacement(trees(),3):
        if sum(t[0] for t in pieces)!=7 or sum(t[1] for t in pieces)!=8:
            continue
        x=y=0
        edges=[]
        for a,b,e in pieces:
            edges.extend((x+i,y+j) for i,j in e)
            x+=a
            y+=b
        yield tuple(sorted(edges))

def indices(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask^=b

def cuts(m,edges,side):
    # Orient the shore outwards: reverse all arcs when treating X.
    # Return (U,T,W,mask) where no interior arc may run from U to W.
    full=(1<<m)-1
    ends=[(e[side],e[1-side]) for e in edges]
    base=[5-sum(i==v for i,j in ends) for v in range(m)]
    if min(base)<-int(side==0) or sum(r<0 for r in base)>int(side==0):
        return []
    sets=[tuple(indices(i)) for i in range(full+1)]
    found=[]
    for U in range(1,full+1):
        inside=sets[U]
        h=Counter(j for i,j in ends if U>>i&1)
        b=len(h)
        mask=sum(1<<k for k,(i,j) in enumerate(ends) if U>>i&1 and h[j]==1)
        if not mask or b>4 or 4-b>m-len(inside):
            continue
        for tt in it.combinations(sets[full^U],4-b):
            T=sum(1<<i for i in tt)
            W=full^(U|T)
            # If W is nonempty its incoming boundary uses at most T plus
            # matching partners of W. Also each column of W needs >=3 entries.
            if W and (W.bit_count()<b or m-len(inside)-1<3):
                continue
            maxrow=[m-1-(W.bit_count() if U>>i&1 else 0) for i in range(m)]
            if any(r>v for r,v in zip(base,maxrow)):
                continue
            if side==0 and not any(r<v and all(base[j]>=0 for j in range(m) if j!=i)
                                   for i,(r,v) in enumerate(zip(base,maxrow))):
                continue
            # Upper capacity of columns available to rows in U; every column
            # has margin <=4. At least four-|W| matched vertices lie outside W.
            cap=sum(min(4,len(inside)-((U>>j)&1)) for j in sets[U|T])
            must3=max(0,4-W.bit_count())
            cheap=sum(len(inside)-((U>>j)&1)<=3 for j in sets[U|T])
            cap-=max(0,must3-cheap)
            if sum(base[i] for i in inside)>cap:
                continue
            found.append((U,T,W,mask))
    return found

def union(c):
    a=0
    for *_,mask in c: a|=mask
    return a
'''
(work/"shore.py").write_text(src)
exec(src)
import hashlib, json
from collections import Counter
allf=list(forests())
hist=Counter()
survivors=[]
records=[]
for E in allf:
    a,b=cuts(7,E,0),cuts(8,E,1)
    A,B=union(a),union(b)
    score=(A|B).bit_count()
    hist[score]+=1
    if score==12:
        survivors.append((E,len(a),len(b)))
    records.append((E,A,B))
print("work",work)
print("colored forests",len(allf),"individual-cut upper bounds",sorted(hist.items()))
print("digest edges/Xmask/Ymask",hashlib.sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest())
print("full-support shapes",len(survivors),"first three",survivors[:3])
```
