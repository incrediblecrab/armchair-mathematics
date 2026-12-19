```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import ctypes
import os
import subprocess
import tempfile
import numpy as np

# Every interleaving of outer and inner peels is valid. For the identity
# P10, deleting its outermost edge requires a farthest-column peel first,
# then farthest-row, alternating. Deleting its innermost edge requires a
# nearest-row peel first, then nearest-column, alternating independently.
# Reverse the deletions to extend any surviving edge to the original P10.
# Each outer peel shrinks the active interval; each inner peel increases
# the minimum live span. Thus EVERY schedule has the same 284-slot budget.

source = r'''
#include <cstdint>
#include <cstring>
struct Board { uint64_t row[40], col[40]; };
static void dfs(const Board &b,int lo,int hi,int span,int no,int ni,int ori,
                int word,int lost,unsigned char *out){
    int depth=no+ni;
    if(depth==8){out[word]=lost;return;}
    for(int inner=0;inner<2;inner++){
        // 1 = fixed larger endpoint (column), 0 = fixed smaller endpoint.
        int col=inner ? ((ni&1)^ori) : (1^(no&1)^ori);
        // Farthest column = lowest row; nearest row = lowest column.
        int low=col^inner;
        Board c=b;
        int cost=lost, a=col?lo+span:lo, z=col?hi:hi-span;
        for(int v=a;v<=z;v++){
            uint64_t q=col?b.col[v]:b.row[v];
            if(!q){cost+=(v<20);continue;} // charge only first-half slots
            int w=low ? __builtin_ctzll(q) : 63-__builtin_clzll(q);
            int i=col?w:v, j=col?v:w;
            c.row[i]^=uint64_t(1)<<j;
            c.col[j]^=uint64_t(1)<<i;
        }
        // An outer column peel removes every live edge at the current lo;
        // an outer row peel similarly removes the current hi.
        dfs(c,lo+(!inner&&col),hi-(!inner&&!col),span+inner,
            no+!inner,ni+inner,ori,word|(inner<<depth),cost,out);
    }
}
extern "C" void profile(unsigned mask,int width,unsigned char *out){
    Board b={};
    unsigned k=0;
    for(int i=0;i<40;i++)for(int j=i+1;j<40;j++){
        bool missing=false;
        if(j<width) missing=(mask>>(k++))&1;
        if(!missing){b.row[i]|=uint64_t(1)<<j;b.col[j]|=uint64_t(1)<<i;}
    }
    for(int ori=0;ori<2;ori++)dfs(b,0,39,1,0,0,ori,0,0,out+256*ori);
}
'''
ends = list(combinations(range(5), 2))
masks = [m for m in range(1024) if m.bit_count() <= 4]
pairs = [[(l,r) for l in masks for r in masks if l<=r and
          l.bit_count()+r.bit_count()==h] for h in range(5)]

@lru_cache(None)
def endpoint_def(m, width=5):
    es = list(combinations(range(width),2))
    E = {e for k,e in enumerate(es) if m>>k&1}
    deg = [sum(i in e for e in E) for i in range(width)]
    req = []
    for i,j in es:
        mid = range(i+1,j)
        short = any((i,v) in E and (v,j) in E for v in mid)
        long = any((i,v) in E and (v,w) in E and (w,j) in E
                   for v,w in combinations(mid,2))
        if not (short or long):
            continue
        known = [v for v in range(width) if (v<i or v>j) and
                 tuple(sorted((i,v))) in E and tuple(sorted((j,v))) in E]
        if (long and known) or any(e in E for e in combinations(known,2)):
            return 9
        cap = 0 if long else 9-len(known)
        k = 50-(40-width)-deg[i]-deg[j]-cap
        if k>0:
            req.append((i,j,k))
    @lru_cache(None)
    def visit(d):
        cost = sum(d)
        gap,i,j = max(((k-d[i]-d[j],i,j) for i,j,k in req), default=(0,0,0))
        if gap<=0: return cost
        if cost+gap>8: return 9
        best = 9
        for a in range(gap+1):
            t = list(d); t[i]+=a; t[j]+=gap-a
            best = min(best,visit(tuple(t)))
            if best==cost+gap: break
        return best
    return visit((0,)*width)

with tempfile.TemporaryDirectory() as td:
    cc = os.path.join(td,"schedule.cpp")
    so = os.path.join(td,"schedule.so")
    with open(cc,"w") as f: f.write(source)
    subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",cc,"-o",so],check=True)
    lib = ctypes.CDLL(so)
    lib.profile.argtypes = [ctypes.c_uint,ctypes.c_int,np.ctypeslib.ndpointer(np.uint8,flags="C_CONTIGUOUS")]
    lib.profile.restype = None
    def profile(m,w):
        a = np.empty((2,256),dtype=np.uint8)
        lib.profile(m,w,a)
        return a

    # Adding red edges only enlarges the surviving graph after any peel:
    # survival means the edge AND some more extreme edge were present.
    # All-red unmasked edges therefore give rigorous LOWER bounds on holes.
    # Reflecting the right block toggles orientation but not the schedule.
    H = {m:profile(m,5) for m in masks}
    assert not H[0].any()
    assert all(int(H[m][:,0].min())>=m.bit_count() for m in masks)
    costs = {(l,r):int((H[l]+H[r][::-1]).max()) for ps in pairs for l,r in ps}
    print("h, maximal-schedule lower bound histogram:",
          [(h,dict(sorted(Counter(costs[p] for p in ps).items())))
           for h,ps in enumerate(pairs)],flush=True)
    for s in range(5):
        for h in [s]+list(range(s)):
            ps = pairs[h]
            keep = [(l,r) for l,r in ps if endpoint_def(l)+endpoint_def(r)<=8-2*s]
            newbad = [p for p in keep if costs[p]>s]
            print("s,h,total,prior_excluded,new_peel_excluded,open:",
                  s,h,len(ps),len(ps)-len(keep),len(newbad),len(keep)-len(newbad),flush=True)
            if newbad:
                l,r = newbad[0]
                z = H[l]+H[r][::-1]
                d,word = np.unravel_index(z.argmax(),z.shape)
                print(" example L,R,orientation,schedule,guaranteed holes:",l,r,int(d),
                      ''.join("I" if word>>i&1 else "O" for i in range(8)),int(z[d,word]),flush=True)

    # Jointly refine masks by the 5 free colors to vertex 5 on each side.
    # Eliminate dominated extensions (a lower deficit AND componentwise
    # lower hole profile can replace a worse extension in this relaxation).
    six = list(combinations(range(6),2))
    ext = {}
    unique = {}
    for m in masks:
        options = []
        for b in range(32):
            mm = sum(1<<six.index(e) for k,e in enumerate(ends) if m>>k&1)
            mm |= sum(1<<six.index((i,5)) for i in range(5) if b>>i&1)
            d = endpoint_def(mm,6)
            if d>8: continue
            a = profile(mm,6)
            if int(a.max())>4: continue
            if any(dd<=d and np.all(aa<=a) for dd,aa in options): continue
            options = [(dd,aa) for dd,aa in options if not(d<=dd and np.all(a<=aa))]
            options.append((d,a))
        ids=[]
        for d,a in options:
            key=(d,a.tobytes())
            if key not in unique:
                unique[key]=len(unique)
            ids.append(unique[key])
        ext[m]=tuple(sorted(ids))
    vals = [(d,np.frombuffer(raw,dtype=np.uint8).reshape(2,256)) for d,raw in unique]
    print("width6 distinct nondominated profiles:",len(vals),flush=True)
    @lru_cache(None)
    def join(i,j):
        d,a=vals[i]; e,b=vals[j]
        return d+e,int((a+b[::-1]).max())
    for s in range(5):
        for h in [s]+list(range(s)):
            remaining = [(l,r) for l,r in pairs[h] if costs[l,r]<=s
                         and endpoint_def(l)+endpoint_def(r)<=8-2*s]
            newly = []
            for l,r in remaining:
                good=False
                for i in ext[l]:
                    for j in ext[r]:
                        d,c=join(min(i,j),max(i,j))
                        if d<=8-2*s and c<=s:
                            good=True;break
                    if good:break
                if not good:newly.append((l,r))
            print("width6 s,h,new_exclusions,open,examples:",s,h,len(newly),
                  len(remaining)-len(newly),newly[:3],flush=True)
```
