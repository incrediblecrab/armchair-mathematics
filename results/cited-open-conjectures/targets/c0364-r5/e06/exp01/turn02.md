```python
from pathlib import Path
import sys, subprocess, shutil, ctypes, pickle, time
from collections import Counter
import numpy as np

work = Path("/tmp/ktt8_nljfcii5")
sys.path.insert(0, str(work))
from ktt import pad, parts, lr, gaps

H = np.load(work/"H.npy")
masks = (np.abs(H).reshape(-1,3,8) @ (1 << np.arange(8))).astype(np.uint8)
def order(ijk):
    i,j,k = map(int,ijk)
    r = i.bit_count()
    prefix = (1 << r)-1
    return (min(r,8-r), int(k!=prefix), max(i,j,k), k, i, j)
masks = np.ascontiguousarray(sorted(masks.tolist(),key=order), dtype=np.uint8)
np.save(work/"masks.npy",masks)

src = r'''
#include <vector>
#include <cstdint>
#include <algorithm>
extern "C" const int* strict8(const int16_t* ss, const int16_t* part,
 const int* offsets, int s, const int16_t* v, const int16_t* vs,
 const uint8_t* h, int nh, int* count) {
    static std::vector<int> out;
    out.clear();
    std::vector<std::vector<int>> allowed(s+1);
    for (int u=8; u<=s-8; ++u) {
        for (int a=offsets[u]; a<offsets[u+1]; ++a) {
            const int16_t* p=part+8*a;
            if (p[7]) continue;
            bool ok=true;
            for (int i=0;i<8;i++) if (p[i]>=v[i]) {ok=false;break;}
            if(ok) allowed[u].push_back(a);
        }
    }
    for (int u=8; u<=s/2; ++u) {
        for(int a:allowed[u]) for(int b:allowed[s-u]) {
            if(2*u==s && a>b) continue;
            if(part[8*a]+part[8*b]<=v[0]) continue;
            const int16_t *x=ss+256*a, *y=ss+256*b;
            int k=0;
            for(;k<nh;k++)
                if(x[h[3*k]]+y[h[3*k+1]]<=vs[h[3*k+2]]) break;
            if(k==nh) {out.push_back(a);out.push_back(b);}
        }
    }
    *count=out.size()/2;
    return out.data();
}
'''
(work/"strict.cc").write_text(src)
cpp = shutil.which("c++") or shutil.which("g++")
if cpp:
    subprocess.run([cpp,"-O3","-std=c++11","-shared","-fPIC",str(work/"strict.cc"),
                    "-o",str(work/"strict.so")],check=True)
    strict=ctypes.CDLL(str(work/"strict.so")).strict8
    ptr=ctypes.c_void_p
    ci=ctypes.c_int
    strict.argtypes=[ptr,ptr,ptr,ci,ptr,ptr,ptr,ci,ctypes.POINTER(ci)]
    strict.restype=ctypes.POINTER(ci)

bound=29 if cpp else 22
P=[pad(p,8) for u in range(bound+1) for p in parts(u,8,u)]
idx={p:j for j,p in enumerate(P)}
A=np.ascontiguousarray(P,dtype=np.int16)
off=np.searchsorted(A.sum(axis=1),np.arange(bound+2)).astype(np.int32)
bits=((np.arange(256)[:,None]>>np.arange(8))&1).astype(np.int16)
ss=np.ascontiguousarray(A@bits.T)
def search(s,v):
    vi=idx[v]
    if cpp:
        count=ci()
        ans=strict(ss.ctypes.data,A.ctypes.data,off.ctypes.data,s,A[vi].ctypes.data,
                   ss[vi].ctypes.data,masks.ctypes.data,len(masks),ctypes.byref(count))
        if not count.value: return ()
        return np.ctypeslib.as_array(ans,shape=(count.value,2)).copy()
    i,j,k=masks.T
    result=[]
    buckets={u:[a for a in range(off[u],off[u+1]) if P[a][-1]==0 and
                np.all(A[a]<A[vi])] for u in range(8,s-7)}
    for u in range(8,s//2+1):
        for a in buckets[u]:
            for b in buckets[s-u]:
                if 2*u==s and a>b: continue
                if np.all(ss[a,i]+ss[b,j]>ss[vi,k]):
                    result.append((a,b))
    return result

t=time.monotonic()
print("Testing all normalized strict boundaries, unordered inputs, by increasing |nu|",flush=True)
for s in range(16,bound+1):
    found=[]
    for q in parts(s-8,8,s-8):
        v=tuple(1+x for x in pad(q,8))
        found.extend((P[a],P[b],v) for a,b in search(s,v))
    with (work/f"strict{s}.pkl").open("wb") as f: pickle.dump(found,f)
    # This flag-dimension expression is diagnostic; no boundary is discarded on its value.
    def statistic(b):
        return 21-sum(t*(t-1)//2 for p in b for t in Counter(p).values())
    hist=Counter(statistic(b) for b in found)
    print(s,len(found),"flag statistic",dict(sorted(hist.items())),
          "elapsed",round(time.monotonic()-t,1),flush=True)
    if found:
        for b in (found[0],found[-1]):
            assert np.min(H@np.array(sum(b,())))>=1
    if time.monotonic()-t>190: break
```

