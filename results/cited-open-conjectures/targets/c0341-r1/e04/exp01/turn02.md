```python
from pathlib import Path
src = r'''
from functools import reduce
from math import gcd
from time import monotonic
E = [(4*j+i,4*j+(i+1)%4) for j in range(2) for i in range(4)]
E += [(i,i+4) for i in range(4)] + [(0,2),(5,7)]
adj = [[] for _ in range(8)]
for j,(u,v) in enumerate(E):
    adj[u].append((v,1<<j))
    adj[v].append((u,1<<j))
cycles = set()
def dfs(s,u,seen,m):
    for v,b in adj[u]:
        if v==s and seen.bit_count()>=3:
            cycles.add(m|b)
        elif v>s and not (seen>>v)&1:
            dfs(s,v,seen|1<<v,m|b)
for s in range(8):
    dfs(s,s,1<<s,0)
cycles = sorted(cycles,key=lambda c:(c.bit_count(),c))
sigs = [0,1,3,5,6,7,15,17,18,19,20,21,22,23,25,26,27,28,30,51,53,54,60,83,85,90,99]
cuts = [sum(1<<j for j,(u,v) in enumerate(E) if (s>>u ^ s>>v)&1) for s in range(128)]
def bits(b):
    while b:
        t = b & -b
        yield t.bit_length()-1
        b -= t

# Cone coordinates: h, s=q-5h, z_e=L_e-b_e*h. The h=1 slice is
# the parameter polyhedron. For b=1 it contains every parity-correct
# domain in the same switching class. h=0 gives recession directions.
def enumerate_rays(p,b=None,deadline=float("inf")):
    if b is None: b = (1,)*14
    d = 16
    R = [tuple(int(i==j) for j in range(d)) for i in range(d)]
    A = [((1<<d)-1) ^ (1<<i) for i in range(d)]  # active inequalities
    odds = [c for c in cycles if (c&p).bit_count()%2]
    stages=[]
    for step,c in enumerate(odds):
        if monotonic()>deadline: raise TimeoutError((step,len(R),max(stages,default=0)))
        js = tuple(bits(c))
        a = sum(b[j] for j in js)-7
        f = [a*v[0]-v[1]+sum(v[2+j] for j in js) for v in R]
        pos = [i for i,t in enumerate(f) if t>0]
        neg = [i for i,t in enumerate(f) if t<0]
        col = 1<<(d+step)
        B = [v for i,v in enumerate(R) if f[i]>=0]
        D = [v | (col if f[i]==0 else 0) for i,v in enumerate(A) if f[i]>=0]
        if neg and pos:
            # Facet incidence bitsets; two rays are adjacent iff no third
            # ray belongs to the smallest old face containing both.
            width = (len(R)+7)//8
            rows = [bytearray(width) for _ in range(d+step)]
            for i,ls in enumerate(A):
                byte,mask = i//8,1<<(i%8)
                for j in bits(ls): rows[j][byte] |= mask
            rows = [int.from_bytes(row,'little') for row in rows]
            for i in neg:
                ai = A[i]
                active = sorted(bits(ai),key=lambda j:rows[j].bit_count())
                for j in pos:
                    common = ai&A[j]
                    if common.bit_count()<d-2: continue
                    face = (1<<len(R))-1
                    for t in active:
                        if common>>t&1:
                            face &= rows[t]
                            if face.bit_count()==2: break
                    if face.bit_count()!=2: continue
                    v = tuple(f[j]*x-f[i]*y for x,y in zip(R[i],R[j]))
                    g = reduce(gcd,v)
                    B.append(tuple(x//g for x in v))
                    D.append(common|col)
                if monotonic()>deadline: raise TimeoutError((step,len(R),len(B)))
        R,A = B,D
        stages.append(len(R))
    assert len(set(R)) == len(R)
    for v in R:
        assert min(v)>=0 and all(sum(v[2+j]+v[0]*b[j] for j in bits(c))>=7*v[0]+v[1] for c in odds)
    # Independent recession check: signed odd-cycle covers, plus orthant.
    masks=sorted((p^cut for cut in cuts),key=int.bit_count)
    joins=[]
    for m in masks:
        if not any((t&m)==t for t in joins): joins.append(m)
    expected={(0,1)+tuple(m>>j&1 for j in range(14)) for m in joins}
    expected.update((0,0)+tuple(int(i==j) for i in range(14)) for j in range(14))
    assert {v for v in R if v[0]==0}==expected
    return R, max(stages,default=16)
'''
Path("cap8_exact.py").write_text(src)
from cap8_exact import *
from collections import Counter
import json
start=monotonic()
for p in sigs:
    try:
        R,peak=enumerate_rays(p,deadline=start+145)
    except TimeoutError as e:
        print("next signature",p,"partial DD stage,old rays,new rays:",e,flush=True)
        break
    V=[v for v in R if v[0]]
    Path(f"cap8_V_{p}.json").write_text(json.dumps(V,separators=(',',':')))
    print("signature",p,"vertices",len(V),"ray count",len(R)-len(V),
          "peak",peak,"distinct (q numerator,h)",len({(5*v[0]+v[1],v[0]) for v in V}),
          "elapsed",round(monotonic()-start,2),flush=True)
```
