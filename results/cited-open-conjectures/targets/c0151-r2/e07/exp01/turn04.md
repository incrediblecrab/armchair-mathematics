```python
import base64, hashlib, json, zlib
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
import numpy as np

encoded = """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"""
packet = zlib.decompress(base64.b64decode(encoded, validate=True))
digest = hashlib.sha256(packet).hexdigest()
assert digest == "023bb0e0111b2564d38793053eefd3ee3d59dd18a122f9f4c71906d228f53bba"
cert = json.loads(packet)
d = cert["den"]
assert type(d) is int and d > 0
print("Replacement JSON bytes, SHA-256, coefficient denominator:", len(packet), digest, d)

# Use the actual labeled masks, not the discovery code's flag-feature tables.
edges = list(combinations(range(6), 2))
H = np.arange(32768)
def edge(i,j):
    return (H >> edges.index(tuple(sorted((i,j))))) & 1
def mask(vertices):
    return sum(edge(i,j) << k for k,(i,j) in enumerate(combinations(vertices,2)))
H = H[np.logical_and.reduce([mask(q) != 63 for q in combinations(range(6),4)])]
assert len(H) == 27626
bad = np.logical_or.reduce([edge(i,j)+edge(i,k)+edge(j,k)==1 for i,j,k in combinations(range(6),3)])
def adjusted(i,j):
    a,b = edge(i,0),edge(j,0)
    c,e = edge(i,1),edge(j,1)
    # u(2a+b)=b-a and z(2a+b)=5-a-b-11ab.
    return 96*edge(0,1)+48*(b-a)*(e-c)+(5-a-b-11*a*b)*(5-c-e-11*c*e)
bare = 640*edge(2,3)*edge(4,5)*(4096-adjusted(2,3)*adjusted(4,5))-17*bad
R = bare.astype(object)*d

def flag_id(r, free):
    if r==0:
        return sum(edge(i,j) for i,j in combinations(free,2))
    patterns = [sum(edge(j,i) << j for j in range(r)) for i in free]
    if r==4:
        return patterns[0]
    a,b = patterns
    return 8*np.minimum(a,b)+2*np.maximum(a,b)+edge(*free)

blocks = Counter()
densities = []
for record in cert["terms"]:
    kind,*args,n = record
    assert type(n) is int and n > 0
    if kind == "sq":
        r,h,entries = args
        assert r in (0,2,4)
        width = {0:4,2:32,4:16}[r]
        v = np.zeros(width,dtype=object)
        for t,c in entries:
            assert 0<=t<width and v[t]==0 and type(c) is int and c!=0
            v[t]=c
        s=(6-r)//2
        f,g=flag_id(r,range(r,r+s)),flag_id(r,range(r+s,6))
        local=v[f]*v[g]
        blocks[r,h]+=1
    else:
        assert kind in ("lo","hi")
        r=4
        h,=args
        local=(9*edge(4,5)-4 if kind=="lo" else 2-3*edge(4,5)).astype(object)
        densities.append((kind,h,str(Fraction(n,d*5898240))))
    R -= n*local*(mask(range(r))==h)
print("PSD blocks and counts of positive rational rank-one summands:", sorted(blocks.items()))
print("Density terms (kind, labeled root mask, normalized multiplier):", densities)

# Average the independently evaluated coefficient over each orbit. Every
# permutation is equally likely for iid slots, even if some vertices coincide.
idx = {int(h):i for i,h in enumerate(H)}
P = list(permutations(range(6)))
seen=set()
positive=[]
class_counts=Counter()
mask_counts=Counter()
for h in idx:
    if h in seen: continue
    E = {e for k,e in enumerate(edges) if (h >> k)&1}
    orbit={sum(1<<k for k,(i,j) in enumerate(edges) if tuple(sorted((p[i],p[j]))) in E) for p in P}
    assert not (orbit & seen) and orbit.issubset(idx)
    seen.update(orbit)
    indices=[idx[m] for m in orbit]
    val=Fraction(sum(int(R[i]) for i in indices),len(orbit)*d*5898240)
    assert val>=0 and all(bool(bad[i])==(val>0) for i in indices)
    class_counts[val>0]+=1
    mask_counts[val>0]+=len(orbit)
    if val>0: positive.append((val,h))
assert len(seen)==27626
print("Zero/positive classes:",class_counts[False],class_counts[True])
print("Zero/positive labeled masks:",mask_counts[False],mask_counts[True])
v,h=min(positive)
print("Minimum positive normalized residual and example mask:",str(v),hex(h))
print("Strengthened lower coefficient on P1:",str(Fraction(17,5898240)+v))
```
