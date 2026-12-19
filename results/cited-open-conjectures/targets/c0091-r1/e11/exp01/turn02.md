```python
import ctypes as ct
import itertools as it
import json
import shutil
import subprocess
import time
from pathlib import Path
import numpy as np

w = Path("sixtrack-gas5j3_j")
D = np.load(w/"base.npz")
rows, rank, normal, powers, tables, C = (D[k] for k in ("rows","rank","normal","powers","tables","C"))
meta = json.loads((w/"shores.json").read_text())
N = len(rows)
W = (N+63)//64
ij = list(it.combinations(range(6),2))
pairs = list(it.permutations(range(4),2))
pid = {p:k for k,p in enumerate(pairs)}
def orbit(d):
    z = normal[d[..., :1], d]
    return rank[z[...,1:] @ powers]
def pack(t):
    return np.packbits(np.pad(t, ((0,0),)*(t.ndim-1)+((0,W*64-N),)), axis=-1, bitorder='little').copy().view(np.uint64)
def save(name,a):
    np.save(w/(name+'.npy'), np.ascontiguousarray(a))

start = time.monotonic()
swap = []
for i,j in ij:
    d = rows.copy()
    d[:,[i,j]] = d[:,[j,i]]
    swap.append(orbit(d))
swap = np.array(swap)
rev = orbit(np.array([pid[y,x] for x,y in pairs],np.uint8)[rows])
ids = np.arange(N,dtype=np.int32)
assert all(np.array_equal(s[s],ids) for s in swap) and np.array_equal(rev[rev],ids)
save("swap",swap)
save("rev",rev)
save("roots",pack(tables))
save("cyl",pack(C))

# q indexes the colours on the new pairs (b,x),(d,y).
# For invalid targets use a sentinel indexing an always-zero input bit.
L = np.full((12,12,4,2),255,np.uint8)
for u,(b,x) in enumerate(pairs):
    for v,(d,y) in enumerate(pairs):
        if b != d:
            old = [(pid[a,b],pid[c,d]) for a,c in it.product(range(4),repeat=2)
                   if a!=b and c!=d and len({a,d,x})==len({c,b,y})==2]
            assert len(old)==4
            L[u,v] = old
pred = np.full((15, W*64,4), N, np.int32)
for t,(i,j) in enumerate(ij):
    l = L[rows[:,i],rows[:,j]]
    good = np.nonzero(l[:,0,0]!=255)[0]
    d = rows[good].copy()
    for k in range(4):
        d[:,[i,j]]=l[good,k]
        pred[t,good,k]=orbit(d)
save("pred",pred)
def match(vs):
    if not vs:
        yield ()
    for j in vs[1:]:
        for m in match([k for k in vs[1:] if k!=j]):
            yield ((vs[0],j),)+m
ms=list(match(list(range(6))))
for r,e in enumerate(ij):
    a,b=e
    for m,c in zip(ms,C):
        out = np.r_[c,False][pred[r,:N]].any(axis=1)
        n = [e]+[f for f in m if a not in f and b not in f]
        expected = np.logical_and.reduce([np.array(pairs)[rows[:,i],0]!=np.array(pairs)[rows[:,j],0] for i,j in n])
        assert np.array_equal(out,expected)
print("225 exact full-orbit cylinder transfers passed",flush=True)

# Keep all distinct oriented seed tables, recording a reconstructible order.
# left[h] tests the row after indexing it by order[h]; right[h] also reverses each pair.
left,right,orders,seen = [],[],[],{}
def orient(k, p, act):
    if k==5:
        block = pack(tables[:,act])
        for h,row in enumerate(block):
            key = row.tobytes()
            if key not in seen:
                seen[key]=len(left)
                left.append(row.copy())
                right.append(pack(tables[h,act[rev]]))
                orders.append((h,p))
        return
    orient(k+1,p,act)
    for j in range(k+1,6):
        q = p.copy()
        q[k],q[j] = q[j],q[k]
        orient(k+1,q,swap[ij.index((k,j))][act])
orient(0,list(range(6)),ids)
left,right=np.array(left),np.array(right)
save("left",left)
save("right",right)
(w/"orders.json").write_text(json.dumps(orders))
print(len(left),"distinct oriented seeds;",round(time.monotonic()-start,2),"seconds",flush=True)

src=r'''
#include <stdint.h>
#include <string.h>
#define N 124432
#define W ((N+63)/64)
static unsigned char unpack[256][8];
void init(void){
    for(int i=0;i<256;i++)for(int j=0;j<8;j++)unpack[i][j]=(i>>j)&1;
}
void image(const uint64_t *a, const int32_t *p, uint64_t *b){
    unsigned char f[W*64+1];
    const unsigned char *s=(const unsigned char*)a;
    for(int i=0;i<W*8;i++)memcpy(f+i*8,unpack[s[i]],8);
    f[N]=0;
    unsigned char *o=(unsigned char*)b;
    for(int i=0;i<W*8;i++){
        unsigned v=0;
        for(int j=0;j<8;j++,p+=4)v|=(unsigned)(f[p[0]]|f[p[1]]|f[p[2]]|f[p[3]])<<j;
        o[i]=v;
    }
}
int subset(const uint64_t *a,const uint64_t *b){
    for(int j=0;j<W;j++)if(a[j]&~b[j])return 0;
    return 1;
}
int contains(const uint64_t *a,const uint64_t *sets,int n){
    for(int i=0;i<n;i++,sets+=W)if(subset(sets,a))return i;
    return -1;
}
int miss(const uint64_t *a,const uint64_t *sets,int n){
    for(int i=0;i<n;i++,sets+=W){
        int j=0;while(j<W && !(sets[j]&a[j]))j++;
        if(j==W)return i;
    }
    return -1;
}
'''
(w/"fast.c").write_text(src)
cc = shutil.which("cc") or shutil.which("gcc")
assert cc, "native accelerator unavailable"
subprocess.run([cc,"-O3","-march=native","-shared","-fPIC",str(w/"fast.c"),"-o",str(w/"fast.so")],check=True)
(w/"lib.py").write_text('''import numpy as np, ctypes as ct, json, itertools as it
from pathlib import Path
w=Path(__file__).resolve().parent
def load(s): return np.load(w/(s+'.npy'),mmap_mode='r')
roots,cyl,left,right,pred,swap,rev=map(load,('roots','cyl','left','right','pred','swap','rev'))
meta=json.loads((w/'shores.json').read_text())
orders=json.loads((w/'orders.json').read_text())
ij=list(it.combinations(range(6),2))
N=len(rev); W=roots.shape[1]
lib=ct.CDLL(str(w/'fast.so')); lib.init()
A=np.ctypeslib.ndpointer(np.uint64,flags='C_CONTIGUOUS')
I=np.ctypeslib.ndpointer(np.int32,flags='C_CONTIGUOUS')
lib.image.argtypes=[A,I,A];lib.image.restype=None
lib.subset.argtypes=[A,A]
for fn in (lib.miss,lib.contains): fn.argtypes=[A,A,ct.c_int]
def image(x,r):
    y=np.empty(W,np.uint64);lib.image(x,pred[r],y);return y
def contains(x,sets):return lib.contains(x,sets,len(sets))
def miss(x,sets):return lib.miss(x,sets,len(sets))
def size(x):return int.from_bytes(x.tobytes(),'little').bit_count()
''')
import sys
sys.path.insert(0,str(w.resolve()))
import lib as f
stats=[]
for h,x in enumerate(f.roots):
    missed=f.miss(x,f.right)
    assert missed==-1,(h,f.orders[missed])
    counts=[0,0,0]
    sizes=[]
    for r in range(15):
        y=f.image(x,r)
        assert np.array_equal(y,pack(np.r_[tables[h],False][pred[r,:N]].any(axis=1)))
        bad=f.miss(y,f.right)
        assert bad==-1,(h,ij[r],f.orders[bad])
        k=0 if f.contains(y,f.cyl)>=0 else (1 if f.contains(y,f.left)>=0 else 2)
        counts[k]+=1
        sizes.append(f.size(y))
    stats.append(counts)
    print(meta[h]["name"],"child sizes",min(sizes),max(sizes),"cylinder/seed/unresolved",*counts)
print("total",np.sum(stats,axis=0).tolist(),"elapsed",round(time.monotonic()-start,2),flush=True)
```
