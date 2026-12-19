```python
import ctypes, itertools, math, os, shutil, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
import numpy as np

work = Path(tempfile.mkdtemp(prefix="lr_peel_"))
print("work:", work, flush=True)
src = r'''
#include <algorithm>
#include <cstdint>
using namespace std;
using Z=int64_t;
struct LR {
    int n,a[9]{},b[17]{},v[9]{},used[9][9]{},pref[9][9]{};
    Z cap,ans=0;
    void row(int i);
    void fill(int i,int j,int s,const int *lo,const int *hi,const int *least,const int *most){
        if(ans==cap) return;
        if(j>i){row(i+1);return;}
        int left=v[i]-a[i]-s;
        int l=max(lo[j],left-most[j+1]), h=min(hi[j],left-least[j+1]);
        if(i) h=min(h,a[i-1]-a[i]+(j?pref[i-1][j-1]:0)-s);
        for(int z=l;z<=h && ans<cap;z++){
            pref[i][j]=s+z;
            used[i+1][j]=used[i][j]+z;
            fill(i,j+1,s+z,lo,hi,least,most);
        }
    }
};
void LR::row(int i){
    if(i==n){++ans;return;}
    int lo[9]{},hi[9]{},least[10]{},most[10]{};
    for(int j=i;j>=0;j--){
        lo[j]=max(0,b[j+n-1-i]-used[i][j]);
        hi[j]=b[j]-used[i][j];
        if(j) hi[j]=min(hi[j],used[i][j-1]-used[i][j]);
        if(lo[j]>hi[j]) return;
        least[j]=least[j+1]+lo[j];most[j]=most[j+1]+hi[j];
    }
    int w=v[i]-a[i];
    if(least[0]<=w && w<=most[0]) fill(i,0,0,lo,hi,least,most);
}
extern "C" Z countlr(int n,const int *a,const int *b,const int *v,Z cap){
    LR z{}; z.n=n;z.cap=cap;int diff=0;
    for(int i=0;i<n;i++){
        z.a[i]=a[i];z.b[i]=b[i];z.v[i]=v[i];
        if(a[i]<0||b[i]<0||v[i]<a[i]||v[i]-a[i]>b[0])return 0;
        if(i&&(a[i]>a[i-1]||b[i]>b[i-1]||v[i]>v[i-1]))return 0;
        diff+=v[i]-a[i]-b[i];
    }
    if(!diff)z.row(0);
    return z.ans;
}
'''
(work/"lr.cpp").write_text(src)
subprocess.run([shutil.which("c++") or "g++", "-std=c++11","-O3","-shared","-fPIC",
                str(work/"lr.cpp"),"-o",str(work/"lr.so")], check=True)

helpers = '''
import ctypes
from pathlib import Path
lib=ctypes.CDLL(str(Path(__file__).with_name("lr.so")))
ip=ctypes.POINTER(ctypes.c_int)
lib.countlr.argtypes=[ctypes.c_int,ip,ip,ip,ctypes.c_int64]
lib.countlr.restype=ctypes.c_int64
def lr(a,b,v,cap=2**62):
    n=max(map(len,(a,b,v)))
    assert n<=8
    A=ctypes.c_int*n
    ans=lib.countlr(n,A(*a),A(*b),A(*v),cap)
    if ans==2**62: raise OverflowError("uncertified count")
    return ans
def times(m,t): return tuple(m*x for x in t)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def fromg(d): return tuple(sum(d[j:]) for j in range(len(d)+1))
'''
(work/"engine.py").write_text(helpers)
import sys
sys.path.insert(0,str(work))
from engine import lr,times,add,fromg
assert lr((2,1),(2,1),(3,2,1))==2

driver = '''
from collections import Counter,defaultdict
import itertools,time
import numpy as np
from engine import lr,times,add,fromg

# Straight-shape tensor-product LR rule: the word is read right-to-left
# along successive rows. Record the least starting gap at each simple root.
def signatures(shape):
    cells=[(i,j) for i,l in enumerate(shape) for j in reversed(range(l))]
    colh=[sum(l>j for l in shape) for j in range(shape[0])]
    tab=[[0]*l for l in shape]; wt=[0]*7; need=[0]*6
    out=defaultdict(Counter)
    def walk(k):
        if k==len(cells):
            out[tuple(wt)][tuple(need)]+=1
            return
        i,j=cells[k]
        lo=tab[i-1][j]+1 if i else 0
        hi=tab[i][j+1] if j+1<shape[i] else 6
        hi=min(hi,7-colh[j]+i)
        for t in range(lo,hi+1):
            tab[i][j]=t;wt[t]+=1
            if t:
                old=need[t-1];need[t-1]=max(old,wt[t]-wt[t-1])
            walk(k+1)
            if t: need[t-1]=old
            wt[t]-=1
    walk(0)
    return out

def bottom(p,q,r,deadline):
    mu=(p,p,q,q,r,r,0); C=(1,3,5)
    parents=[tuple(t-(j==i) for j,t in enumerate(mu)) for i in C]
    balanced=tuple(3*t-(j in C) for j,t in enumerate(mu))
    sig=[signatures(s) for s in parents]
    weights=sorted(set.intersection(*(set(s) for s in sig)))
    stats=Counter(); ex=None
    for w in weights:
        if time.monotonic()>deadline:
            print("PARTIAL", (p,q,r), "common weights:",len(weights),dict(stats),flush=True)
            return False
        # A gap >= the length of the following skew row disconnects it
        # from its predecessor. Larger gaps give exactly the same LR counts
        # at every stretch, so this finite grid covers unbounded alpha.
        dims=tuple(x+1 for x in w[1:])
        ok=np.ones(dims,dtype=bool)
        for s in sig:
            t=np.zeros(dims,dtype=np.int64)
            for d,mult in s[w].items(): t[d]=mult
            for j in range(6): t=t.cumsum(axis=j)
            ok &= (t==1)
        stats["weights_done"]+=1
        stats["qualifying_clipped_gaps"]+=int(ok.sum())
        if not ok.any(): continue
        stats["qualifying_weights"]+=1
        maximal=ok.copy()
        for j in range(6):
            l=[slice(None)]*6;h=l.copy()
            l[j]=slice(None,-1);h[j]=slice(1,None)
            maximal[tuple(l)] &= ~ok[tuple(h)]
        for idx in np.argwhere(maximal):
            d=tuple(map(int,idx));a=fromg(d);g=add(a,w)
            G=lr(times(3,a),balanced,times(3,g))
            stats["G="+str(G)]+=1
            if ex is None or G!=1:
                bases=tuple(lr(a,s,g) for s in parents)
                assert bases==(1,1,1)
                A=tuple(t+1 for t in a)+(0,)
                V=tuple(t+1 for t in g)+(1,)
                F=tuple(lr(times(m,A),times(m,mu+(0,)),times(m,V)) for m in (1,2,3))
                ex=(a,mu,g,bases,G,F)
                if G!=1:
                    print("EXCEPTION",ex,flush=True)
                    return False
    print("COMPLETE",(p,q,r),"common weights",len(weights),dict(stats),"example",ex,flush=True)
    return True
'''
(work/"bottom.py").write_text(driver)
from bottom import bottom
deadline=time.monotonic()+235
for p in (3,4):
    for r,q in itertools.combinations(range(1,p),2):
        if not bottom(p,q,r,deadline): break
    else: continue
    break
```
