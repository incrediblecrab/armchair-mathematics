```python
from pathlib import Path
w = Path("/home/runner/work/_temp/w/ktt_six__16d1_kd")
src = r'''
import ctypes as C, json
from itertools import permutations, combinations
from functools import lru_cache
from pathlib import Path
from six import comp, lr

root=Path(__file__).parent
def norm(p): return tuple(x-p[-1] for x in p)
def dual(p): return tuple(p[0]-x for x in reversed(p))
raw=json.loads((root/"atoms.json").read_text())
atoms=sorted({(norm(p),norm(q),norm(comp(r[0],r))) for p,q,r in raw})
atoms=[s for s in atoms if any(any(p) for p in s)]
idx={s:i for i,s in enumerate(atoms)}
actions=[[idx[tuple((dual(s[j]) if d else s[j]) for j in perm)] for s in atoms]
         for d in (0,1) for perm in permutations(range(3))]
def supports(k):
    return [s for s in combinations(range(len(atoms)),k)
            if all(s<=tuple(sorted(g[j] for j in s)) for g in actions[1:])]
def boundary(s):
    t,rem=divmod(sum(map(sum,s)),len(s[0]))
    assert rem==0
    return s[0],s[1],comp(t,s[2])
def tableau(p,q,r):
    n=len(p); used=[0]*n; rows=[]
    def visit(i):
        if i==n: return tuple(rows) if tuple(used)==q else None
        row=[0]*n; prev=rows[-1] if rows else (0,)*n
        width=r[i]-p[i]
        caps=[min(width,q[j]-used[j],used[j-1]-used[j] if j else width) for j in range(i+1)]
        def gen(j,left,b):
            if j==i+1:
                if left: return
                rows.append(tuple(row))
                for k,v in enumerate(row): used[k]+=v
                ans=visit(i+1)
                for k,v in enumerate(row): used[k]-=v
                rows.pop()
                return ans
            for z in range(max(0,left-sum(caps[j+1:])),1+min(left,caps[j],b)):
                row[j]=z
                ans=gen(j+1,left-z,b-z+prev[j])
                if ans is not None: return ans
        return gen(0,width,p[i-1]-p[i] if i else width)
    return visit(0)

@lru_cache(None)
def geom(n):
    V=[(i,j) for i in range(2,n) for j in range(1,i)]
    vid={v:k for k,v in enumerate(V)}
    R=[]
    for i in range(2,n+1):
        for j in range(1,i):
            R.extend([((i,j),(i-1,j-1),(i-1,j),(i,j-1)),
                      ((i-1,j-1),(i-1,j),(i-2,j-1),(i,j)),
                      ((i-1,j),(i,j),(i-1,j-1),(i,j+1))])
    forms=[]
    for rh in R:
        terms=[(1 if k<2 else -1,vid[v]) for k,v in enumerate(rh) if v in vid]
        forms.append("".join(("+" if a==1 else "-")+"x"+str(b) for a,b in terms).lstrip("+"))
    return V,R,forms

@lru_cache(None)
def slack(i,M):
    p,q,r=boundary(atoms[i]); T=tableau(p,q,r); assert T is not None
    n=len(p)*M
    H={}
    for u in range(n+1):
        for j in range(u+1):
            H[u,j]=sum(p[k//M]+sum(T[k//M][l//M] for l in range(k%M,j,M))
                       for k in range(u))
    assert H[n,n]==sum(r)*M
    assert all(H[n,j]==M*sum(p)+sum(q[k//M] for k in range(j)) for j in range(n+1))
    v=tuple(H[a]+H[b]-H[c]-H[d] for a,b,c,d in geom(n)[1])
    assert min(v)>=0
    return v

lib=C.CDLL("libisl.so.23")
ptr=C.c_void_p
cbtype=C.CFUNCTYPE(C.c_int,ptr,ptr)
def fn(name,rest,*args):
    f=getattr(lib,"isl_"+name); f.restype=rest; f.argtypes=list(args); return f
ctx=fn("ctx_alloc",ptr)()
fn("options_set_on_error",C.c_int,ptr,C.c_int)(ctx,1)
reset=fn("ctx_reset_error",None,ptr)
read=fn("set_read_from_str",ptr,ptr,C.c_char_p)
bounded=fn("set_is_bounded",C.c_int,ptr)
scan=fn("set_foreach_point",C.c_int,ptr,cbtype,ptr)
freepoint=fn("point_free",ptr,ptr)
freeset=fn("set_free",ptr,ptr)
errmsg=fn("ctx_last_error_msg",C.c_char_p,ptr)

def count(s,m,M,cap):
    # Infinity is None. A lattice point after dropping a positive-slope
    # inequality is feasible for all sufficiently large finite replacements.
    n=6*M; V,_,forms=geom(n)
    ss=[slack(i,M) for i in s]
    ineq=[]
    for f,col in zip(forms,zip(*ss)):
        if not f or any(a and b is None for a,b in zip(col,m)): continue
        rhs=-sum(a*b for a,b in zip(col,m) if b is not None)
        ineq.append(f+">="+str(rhs))
    txt="{ ["+",".join("x"+str(i) for i in range(len(V)))+"]"+
    ((" : "+" and ".join(ineq)) if ineq else "")+" }"
    S=read(ctx,txt.encode())
    if not S: raise RuntimeError(errmsg(ctx))
    try:
        b=bounded(S)
        if b<0: raise RuntimeError(errmsg(ctx))
        if not b: return cap  # rational recession ray and feasible origin
        z=0
        @cbtype
        def cb(pt,_):
            nonlocal z
            freepoint(pt); z+=1
            return -1 if z==cap else 0
        rc=scan(S,cb,None)
        if rc<0:
            if z!=cap: raise RuntimeError(errmsg(ctx))
            reset(ctx)
        return z
    finally: freeset(S)
'''.replace('str(i) for i in range(len(V)))+"]"+\n', 'str(i) for i in range(len(V)))+"]"+\\\n')
(w/"frontier.py").write_text(src)
import sys, time, random
sys.path.insert(0,str(w))
# Avoid a name collision with the third-party package "six".
import importlib.util
spec=importlib.util.spec_from_file_location("sixlocal",w/"six.py")
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
sys.modules["sixlocal"]=mod
(w/"frontier.py").write_text(src.replace("from six import","from sixlocal import"))
(w/"sixlocal.py").write_text((w/"six.py").read_text())
import frontier as f
S=f.supports(2); U=f.supports(3)
print("nontrivial ordinary atoms / support orbits:",len(f.atoms),len(S),len(U))
rng=random.Random(652)
for M,m in [(1,(1,1,1)),(2,(1,1,1)),(1,(None,2,1)),(2,(None,2,1)),(2,(None,None,2))]:
    t=time.monotonic(); hist={}
    for s in rng.sample(U,50):
        c=f.count(s,m,M,4 if M==1 else 7)
        hist[c]=hist.get(c,0)+1
        if M==1 and None not in m:
            x=tuple(tuple(sum(a) for a in zip(*(f.atoms[i][k] for i in s))) for k in range(3))
            assert c==f.lr(*f.boundary(x),4)
    print(M,m,hist,"seconds",round(time.monotonic()-t,3),flush=True)
```
