```python
from pathlib import Path
import tempfile, shutil, importlib.util, ctypes.util
D = Path(tempfile.mkdtemp(prefix="ktt-four-sites-"))
print("workdir", D, flush=True)
print("executables", {k: shutil.which(k) for k in ("normaliz","4ti2-zsolve","zsolve","z3","sage")})
print("modules", {k: importlib.util.find_spec(k) is not None for k in ("PyNormaliz","z3","ppl","pysat")})
print("libraries", {k: ctypes.util.find_library(k) for k in ("normaliz","z3","isl")}, flush=True)

src = r'''
import numpy as np
from itertools import combinations
from functools import lru_cache

N = 8
sites = [(2,2),(3,2),(2,3),(3,3)]  # omitted coordinate is 8-i-j
pts = [(i,j) for i in range(9) for j in range(9-i)]
ix = {a:k for k,a in enumerate(pts)}
E = np.eye(len(pts),dtype=int)
def e(a): return E[ix[a]]
def pathrows(path): return np.array([e(b)-e(a) for a,b in zip(path,path[1:])])
edges = [pathrows(path) for path in (
    [(i,0) for i in range(9)], [(8-j,j) for j in range(9)], [(0,j) for j in range(9)])]
R = []
for a,b in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for x,y in pts:
        p=(x+a[0],y+a[1]); q=(x+b[0],y+b[1]); s=(p[0]+b[0],p[1]+b[1])
        if p in ix and q in ix and s in ix: R.append(e(p)+e(q)-e((x,y))-e(s))
R=np.array(R)
assert R.shape==(84,45)
S=R[:,[ix[p] for p in sites]]
# Integral affine gauge: h(0,0)=0, lambda_8=mu_8=0.
free=[p for p in pts if p not in [(0,0),(8,0),(0,8)]]
L=np.zeros((45,len(free)),dtype=int)
for k,p in enumerate(free): L[ix[p],k]=1
L[ix[8,0]]=L[ix[7,0]]
L[ix[0,8]]=L[ix[1,7]]
n=len(free)
def cone(m,sg):
    # variables: anchor, h2-h1, h3-h1, z-m*h1, t
    A=[]
    def rows(B,U=None,V=None,W=None,T=None):
        k=len(B)
        blocks=[B]+[np.zeros((k,4),int) if x is None else x for x in (U,V,W)]
        blocks.append(np.zeros((k,1),int) if T is None else np.reshape(T,(k,1)))
        A.extend(np.hstack(blocks))
    B=R@L
    rows(B); rows(B,U=S); rows(B,V=S); rows(m*B,W=S)
    for ed in edges: rows(np.vstack((ed[:-1]-ed[1:],ed[-1:]))@L)
    F=np.array([[1,0,0,0],[0,1,0,0],[-1,-1,0,0]])
    G=sg*np.array([0,0,1,-1])
    zero=np.zeros((1,n),int)
    for i,f in enumerate(F):
        for j in range(3):
            if j!=i:
                rows(zero,U=((int(i==1)-int(j==1))*f)[None,:],
                     V=((int(i==2)-int(j==2))*f)[None,:],T=[-1])
        rows(zero,U=(-m*int(i==1)*G)[None,:],V=(-m*int(i==2)*G)[None,:],
             W=G[None,:],T=[-1])
    rows(zero,T=[1])
    A=np.unique(np.array(A),axis=0)
    return A[np.any(A,axis=1)]
def boundary(x):
    return tuple(tuple(map(int,ed@(L@x[:n]))) for ed in edges)

def lr(b):
    lam,mu,nu=b
    if sum(lam)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(lam,nu)): return 0
    k=len(mu)
    @lru_cache(None)
    def visit(i,used,last):
        if i==len(lam): return int(used==mu)
        length=nu[i]-lam[i]
        maxlabel=min(i+1,k)
        caps=[mu[j]-used[j] if j==0 else min(mu[j]-used[j],used[j-1]-used[j])
              for j in range(maxlabel)]
        arr=[0]*k
        def row(j,rem,above):
            if j==maxlabel:
                if rem: return 0
                return visit(i+1,tuple(a+b for a,b in zip(used,arr)),tuple(arr))
            hi=min(rem,caps[j])
            if i: hi=min(hi,lam[i-1]+above-lam[i]-(length-rem))
            total=0
            for v in range(max(0,rem-sum(caps[j+1:])),hi+1):
                arr[j]=v
                total+=row(j+1,rem-v,above+last[j])
            arr[j]=0
            return total
        return row(0,length,0)
    return visit(0,(0,)*k,(0,)*k)
'''
(D/"model.py").write_text(src)
exec(src)
assert lr(((2,1,0),(2,1,0),(3,2,1)))==2
from scipy.optimize import milp, Bounds, LinearConstraint
for m in (2,3):
    for sg in (1,-1):
        A=cone(m,sg)
        name=D/f"joint{m}{'p' if sg==1 else 'n'}"
        name.with_suffix(".in").write_text(
            f"amb_space {A.shape[1]}\ninequalities {len(A)}\n"+
            "\n".join(" ".join(map(str,row)) for row in A)+"\n")
        d=A.shape[1]
        lo=np.full(d,-np.inf); hi=np.full(d,np.inf); lo[-1]=hi[-1]=1
        c=np.zeros(d); c[:n]=L[ix[0,8]]
        ans=milp(c,integrality=np.ones(d),bounds=Bounds(lo,hi),
                 constraints=LinearConstraint(A,0,np.inf),
                 options={"time_limit":12})
        if ans.x is None:
            print(m,sg,"no incumbent",ans.message,flush=True)
            continue
        x=np.rint(ans.x).astype(int)
        assert x[-1]==1 and min(A@x)>=0
        b=boundary(x)
        print("m,sign,cone shape",m,sg,A.shape,"boundary",b,"H(1)",lr(b),
              "offsets u,v,w",x[n:-1].reshape(3,4).tolist(),flush=True)
        np.save(name.with_suffix(".npy"),x)
```
