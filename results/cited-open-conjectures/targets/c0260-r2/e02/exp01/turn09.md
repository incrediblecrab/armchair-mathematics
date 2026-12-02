```python
# Compute an exact, label-independent roster key: the edge-incidence
# profiles in the last run did not distinguish one pair of sources.
import base64, zlib
from collections import Counter
from hashlib import sha256
from random import Random
import networkx as nx

blob = """eNrVl8tuwjAQRff9qWvLqhyVhRtVEe3KSF1QiQX0/zcdZ/xKYsARSVCRIoLjx/GN585wOsr2sgd2OIA+DeQZHTQg6Rd9KdcWfqCl65WuN/iPoMtQn76Hb3IdaQ7XePZdXK/sIWx2b+JEboTpH+HMjfuXk+fTPGbIt5vwyTGfa1XQQCWfusfHcw35vqC169KwCi094Lnd2sbPCa9fN9bPKk9fw8dC3+IT9fo1E/2U188EmPhe+8WO2T2vFjfT8W4R9XOqp12ZfEQQJ+lHy1jSjwbIXqWknw0r8h3vswlzdCrjk3E9XeYLu3J8hnvpe3w/3yR05xqEA7BCMwT1pEZ60X5BLzBGfCbjE+DTGDUd8ok03go/xCJ/uyW+w0fP9+v4BG8tP3+vGOinx3yROtdPYDn94vkb+4tyjQb/3F9Q7S86+ovMO9b4yyZ8U/9rrvGZ0Mh8h7L/mSr/s+waq/rfVz/9mE9U8alt+B7IH/V8lvlun7/l8ofJ3XjN/PFAfsOj+c2M+EyGOchv3yjmt6jOk/JbKf+6jUU+8Vy+5nb+/azNv7vAtXD+7euD9kZ9YCvrA70O3/us+sBsXh8M6hcd+PQVPm9eG9cv5fxR58/9fyiTnEwJrJA/CvXzBUhH7mr8RgmeG7/BwO39+tkuGx/z/CWb7xqfXK2+xyh+6dxJOb++T6X04vGb811yL0vxOz1/wSHXiV+7cX0v3GwK08BmsBaorU9RX5/auvqe6z+JOfVfig/Ux0cxfnX4w/f8+C37SzhNs/hUgU/G+u8PKUQURA=="""
graphs = [nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b64decode(blob)).splitlines()]

def canonical(g):
    n=len(g); length=n*(n-1)//2
    ns=[tuple(g[v]) for v in range(n)]
    ed=list(g.edges())
    def search(part):
        while True:
            color=[0]*n
            for i,cell in enumerate(part):
                for v in cell: color[v]=i
            refined=[]
            for cell in part:
                groups={}
                for v in cell:
                    k=tuple(sorted(color[u] for u in ns[v]))
                    groups.setdefault(k,[]).append(v)
                refined.extend(tuple(groups[k]) for k in sorted(groups))
            if len(refined)==len(part): break
            part=refined
        if len(part)==n:
            word=0
            for u,v in ed:
                i,j=sorted((color[u],color[v]))
                word |= 1 << (length-1-j*(j-1)//2-i)
            return word,1
        _,i=min((len(cell),i) for i,cell in enumerate(part) if len(cell)>1)
        cell=part[i]; minimum=None; multiplicity=0
        for v in cell:
            word,count=search(part[:i]+[(v,),tuple(w for w in cell if w!=v)]+part[i+1:])
            if minimum is None or word<minimum:
                minimum,multiplicity=word,count
            elif word==minimum:
                multiplicity+=count
        return minimum,multiplicity
    word,aut=search([tuple(range(n))])
    pad=(-length)%6
    bits=word<<pad
    s=bytes([n+63]+[63+((bits>>k)&63) for k in range(length+pad-6,-1,-6)])
    return s,aut

rng=Random(44031)
keys=[]; auts=Counter()
for g in graphs:
    s,aut=canonical(g)
    labels=list(range(len(g))); rng.shuffle(labels)
    assert canonical(nx.relabel_nodes(g,dict(enumerate(labels))))==(s,aut)
    assert nx.is_isomorphic(g,nx.from_graph6_bytes(s))
    keys.append(s); auts[aut]+=1
assert len(set(keys))==len(graphs)==31
print("Pairwise distinct exact canonical graph6 records:",len(set(keys)))
print("Automorphism group order: number of sources",sorted(auts.items()))
print("SHA256 of sorted canonical graph6 records, each followed by LF:",
      sha256(b"".join(x+b"\n" for x in sorted(keys))).hexdigest())
```
