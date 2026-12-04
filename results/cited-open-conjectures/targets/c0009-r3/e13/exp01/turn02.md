```python
from pathlib import Path
from hashlib import sha256
from collections import Counter
import ctypes, json, shutil, subprocess

digest = "5a5f0370cbdb04064dc5d3d995c3ec600bb2441d24370093abcab911cfc4f1e8"
file = next(p for p in Path(".").glob("rank94-*/survivors.json")
            if sha256(p.read_bytes()).hexdigest() == digest)
root = file.parent.resolve()
branches = json.loads(file.read_bytes())

# Exact alternating-path test on a partially colored graph. Only bits in
# red[] count as red; a missing bit is not assumed to be blue.
src = r"""
#include <stdint.h>
int alt(int n, const uint32_t *red) {
    int col[32]={0}, row[32]={0}, best=1;
    for(int span=1; span<n; ++span)
        for(int i=0, j=span; j<n; ++i,++j) {
            if (!(red[i] & (1u<<j))) continue;
            int lo=col[j] ? 1+col[j] : 2;
            int hi=row[i] ? 1+row[i] : 2;
            if(hi>col[j]) col[j]=hi;
            if(lo>row[i]) row[i]=lo;
            if(lo>best) best=lo;
            if(hi>best) best=hi;
        }
    return best;
}
"""
(root/"alt.c").write_text(src)
subprocess.run([shutil.which("cc") or "gcc", "-O3", "-shared", "-fPIC",
                str(root/"alt.c"), "-o", str(root/"alt.so")], check=True)
helper = '''
import ctypes
from pathlib import Path
lib=ctypes.CDLL(str(Path(__file__).with_name("alt.so").resolve()))
lib.alt.argtypes=[ctypes.c_int, ctypes.POINTER(ctypes.c_uint32)]
lib.alt.restype=ctypes.c_int
def alt(red):
    return lib.alt(len(red),(ctypes.c_uint32*len(red))(*red))
def core(w,t):
    d=len(w)
    return list(range(t,d))+[-1]+list(range(t))
def possible(w,x,y):
    if min(x,y)==-1: return True
    i,j=sorted((x,y))
    return w[i]=="A" and w[j]=="B"
def masks(w,t,types,oo=0):
    # types in nondecreasing linear gap order; for equal gaps, supplied
    # order is their linear order. side 0 is the prefix of S after v.
    c=core(w,t); d=len(w); seq=[]
    for g in range(len(c)+1):
        seq.extend(-2-i for i,(h,s) in enumerate(types) if h==g)
        if g<len(c): seq.append(c[g])
    cuts=[(t+g if g<=d-t else g-(d-t+1),s) for g,s in types]
    red=[0]*len(seq)
    for j,y in enumerate(seq):
        for i in range(j):
            x=seq[i]
            if min(x,y)>=-1: can=possible(w,x,y)
            elif max(x,y)>=-1:
                u,z=min(x,y),max(x,y); k,s=cuts[-2-u]
                can=z>=0 and ((z<k) if s==0 else (z>=k))
            else:
                u,z=sorted((-2-x,-2-y))
                can=bool(oo & (1<<(z*(z-1)//2+u)))
            if not can:
                red[i]|=1<<j; red[j]|=1<<i
    return red
'''
(root/"r94.py").write_text(helper)
import sys
sys.path.insert(0,str(root))
from r94 import core, possible, masks, alt

# Independently cross-check the DP against the literal two traversals
# on random partial graphs, including deliberately planted copies.
import random
from itertools import combinations
rng=random.Random(78431)
p=(0,8,1,7,2,6,3,5,4)
for case in range(150):
    n=rng.randrange(9,15)
    red=[0]*n
    for i,j in combinations(range(n),2):
        if rng.randrange(100)<45:
            red[i]|=1<<j; red[j]|=1<<i
    if case%3==0:
        q=sorted(rng.sample(range(n),9),reverse=bool(case%2))
        for a,b in zip(p,p[1:]):
            i,j=q[a],q[b]; red[i]|=1<<j; red[j]|=1<<i
    direct=any(all(red[q[a]]>>q[b]&1 for a,b in zip(p,p[1:]))
               for nine in combinations(range(n),9) for q in (nine,nine[::-1]))
    assert (alt(red)>=9)==direct

records=[]
hist={}
for w,t in branches:
    d=len(w); v=d-t; types=[]
    assert alt(masks(w,t,[]))<9
    for g in range(d+2):
        for s in (0,1):
            if alt(masks(w,t,[(g,s)]))<9:
                types.append((g,s))
    records.append((w,t,types))
    key=(w.count("A"),w.count("B"))
    hist.setdefault(key,Counter())[len(types)]+=1
for key,h in hist.items():
    print("split",key,"histogram {number of viable single-outsider types: branches}",
          dict(sorted(h.items())))
    examples=sorted((len(z),w,t,z) for w,t,z in records
                    if (w.count("A"),w.count("B"))==key)
    for i in [0,len(examples)//2,-1]:
        print("  example",examples[i])

# Why the single-outsider test is exact locally: color every possible
# edge blue. A perimeter through v,w needs S-neighbors on both sides
# of w, which the side choice forbids. A perimeter through w but not v
# needs an increasing blue two-edge path between two neighbors of w;
# their intervening S vertices lie in the same unwrapped segment, where
# there is no increasing blue two-edge path. The core itself is blue-safe.
data=json.dumps(records,separators=(",",":")).encode()
(root/"types.json").write_bytes(data)
print("Single-outsider records:",len(records),"viable types:",sum(len(z) for w,t,z in records),
      "SHA-256:",sha256(data).hexdigest())
```
