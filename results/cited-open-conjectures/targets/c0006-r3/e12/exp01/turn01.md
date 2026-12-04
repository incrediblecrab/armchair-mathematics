```python
import os, sys, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="mc3repair_"))
source = r'''
import ctypes, shutil, subprocess, time
from pathlib import Path
import numpy as np
from pysat.solvers import Solver

here = Path(__file__).parent
pairs = ("AB", "AC", "BE", "CD", "DE")
def seed(t):
    return "AB"*t + "A" + "E"*(t+1) + "DC"*t

def coreblue(w):
    a = np.array(list(w))
    M = a[:,None] == a[None,:]
    for x,y in pairs:
        T = (a[:,None] == x) & (a[None,:] == y)
        M |= T | T.T
    return M

def zig(xs):
    return [xs[i//2 if i%2 == 0 else -1-i//2] for i in range(len(xs))]

native = None
cc = shutil.which("cc")
if cc:
    c = here/"interval.c"
    lib = here/"interval.so"
    if not lib.exists():
        c.write_text("""
        #include <stdint.h>
        void interval(int n,const uint8_t *b,int16_t *l,int16_t *r) {
            for(int i=n-1;i>=0;i--){
                int h=i*n+i;
                l[h]=r[h]=1;
                for(int j=i+1;j<n;j++){
                    ++h;
                    int x=l[h-1], y=r[h+n];
                    if(b[h]){
                        if(x<1+r[h+n]) x=1+r[h+n];
                        if(y<1+l[h-1]) y=1+l[h-1];
                    }
                    l[h]=x; r[h]=y;
                }
            }
        }
        """)
        subprocess.run([cc,"-O3","-shared","-fPIC",str(c),"-o",str(lib)],check=True)
    native = ctypes.CDLL(str(lib)).interval
    native.argtypes = [ctypes.c_int,np.ctypeslib.ndpointer(np.uint8,flags="C_CONTIGUOUS"),
                       np.ctypeslib.ndpointer(np.int16,flags="C_CONTIGUOUS"),
                       np.ctypeslib.ndpointer(np.int16,flags="C_CONTIGUOUS")]
    native.restype = None

def dp(M):
    b = np.ascontiguousarray(M, dtype=np.uint8)
    n = len(b)
    L = np.zeros((n,n),np.int16)
    R = np.zeros_like(L)
    if native:
        native(n,b,L,R)
    else:
        ii = np.arange(n)
        L[ii,ii] = R[ii,ii] = 1
        for d in range(1,n):
            i = ii[:-d]; j = i+d
            a=L[i,j-1]; c=R[i+1,j]
            L[i,j]=np.maximum(a,(c+1)*b[i,j])
            R[i,j]=np.maximum(c,(a+1)*b[i,j])
    return L,R

def trace(M,L,R,i,j,m):
    left=True
    p=[]
    while m>1:
        if left:
            p.append(i)
            while j>i and not (M[i,j] and R[i+1,j]>=m-1):
                j-=1
            assert i<j
            i+=1
        else:
            p.append(j)
            while i<j and not (M[i,j] and L[i,j-1]>=m-1):
                i+=1
            assert i<j
            j-=1
        left=not left
        m-=1
    p.append(i if left else j)
    assert p==zig(sorted(p)) and all(M[x,y] for x,y in zip(p,p[1:]))
    return p

def search(w,t,deadline=float("inf"),first=0,last=None):
    n=len(w); B=n+1; q=2*t+1; m=q+1
    assert B==5*t+3
    if last is None: last=n
    C=coreblue(w)
    score=int(dp(C)[0][:,-1].max())
    stats=dict(core=score,gaps=0,models=0,cuts=0)
    if score>=m:
        stats["gaps"]=last-first+1
        return "CORE",stats
    # Old vertex ids are 1..n; n+h means "gap >= h".
    def guard(lo,hi):
        return ([-(n+lo)] if lo else [])+([n+hi] if hi<=n else [])
    pi=zig(list(range(m)))
    neigh=[[] for _ in range(m)]
    for x,y in zip(pi,pi[1:]):
        neigh[x].append(y); neigh[y].append(x)
    with Solver(name="g4") as s:
        for h in range(1,n): s.add_clause([-(n+h+1),n+h])
        for pair in pairs:
            K=[i+1 for i,a in enumerate(w) if a in pair]
            if len(K)!=q: continue
            # One more vertex on this tight clique: only its path neighbours matter.
            for x in range(1,n+1):
                if x in K: continue
                U=sorted(K+[x])
                red=[U[j] for j in neigh[U.index(x)] if not C[x-1,U[j]-1]]
                assert red
                s.add_clause([-x]+[-y for y in red])
            for r in range(q+1):
                lo=K[r-1] if r else 0
                hi=K[r] if r<q else n+1
                U=K[:r]+[0]+K[r:]
                s.add_clause(guard(lo,hi)+[U[j] for j in neigh[r]])
        for g in range(first,last+1):
            ids=list(range(1,g+1))+[0]+list(range(g+1,n+1))
            idx=np.array(ids)-1
            base=C[np.ix_(idx,idx)].copy()
            base[g,:]=base[:,g]=False
            ass=([n+g] if g else [])+([-(n+g+1)] if g<n else [])
            while True:
                if time.monotonic()>deadline:
                    stats["nextgap"]=g
                    return "LIMIT",stats
                if not s.solve(assumptions=ass): break
                stats["models"]+=1
                pos={x for x in s.get_model() if 1<=x<=n}
                sel=np.array([v in pos for v in ids])
                M=base | (sel[:,None] & sel[None,:])
                M[g,:]=M[:,g]=~sel
                L,R=dp(M)
                top=int(L[:,-1].max())
                if top<=q:
                    red=~M; np.fill_diagonal(red,False)
                    triples=sum(int(np.count_nonzero(red[i,j+1:] & red[j,j+1:]))
                                for i in range(B) for j in range(i+1,B) if red[i,j])
                    assert triples==0 and top==q
                    return "HIT",dict(word=w,t=t,gap=g,S=sorted(pos),maxAP=top,redTriangles=triples)
                starts=np.flatnonzero(L[:,-1]>=m)
                chosen=starts if len(starts)<=8 else starts[np.linspace(0,len(starts)-1,8,dtype=int)]
                batch=set()
                for i0 in chosen:
                    i=int(i0)
                    j0=i+int(np.searchsorted(L[i,i:],m))
                    for j in {j0,B-1}:
                        p=trace(M,L,R,i,j,m)
                        lits=set()
                        for a,b in zip(p,p[1:]):
                            if a==g: lits.add(ids[b])
                            elif b==g: lits.add(ids[a])
                            elif not base[a,b]: lits.update((-ids[a],-ids[b]))
                        assert all((x not in pos if x>0 else -x in pos) for x in lits)
                        if g in p:
                            lo=max((ids[a] for a in p if a<g),default=0)
                            hi=min((ids[a] for a in p if a>g),default=n+1)
                            lits.update(guard(lo,hi))
                        batch.add(tuple(sorted(lits)))
                for clause in sorted(batch): s.add_clause(clause)
                stats["cuts"]+=len(batch)
            stats["gaps"]+=1
    return "UNSAT",stats
'''
(work/"repair.py").write_text(source)
sys.path.insert(0,str(work))
import repair
print("MODULE",work,"native",bool(repair.native),flush=True)
start=time.monotonic()
for t in range(2,33):
    status,stats=repair.search(repair.seed(t),t,start+235)
    print(t,status,stats,"seconds",round(time.monotonic()-start,2),flush=True)
    if status in ("HIT","LIMIT"): break
```
