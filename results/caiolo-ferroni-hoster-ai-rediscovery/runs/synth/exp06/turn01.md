```python
from math import comb
from time import perf_counter
from importlib.util import find_spec
from ctypes.util import find_library
from pathlib import Path
import tempfile

src = r'''
from math import comb

def pencil(k, circuit=12):
    u_top = circuit-1
    Q = [[1]]
    for j in range(1,k+1):
        a = Q[-1]
        Q.append([1]+[a[b-1]+(a[b]<<b) for b in range(1,j)]+[1])
    # Each entry is (rank, signed augmented polynomial, polynomial slope).
    # In a tagged interval the one label is fixed; its slope is zero.
    states = {}
    bottom = (0,[1],[0])
    atom = (1,[-1,-1],[0,0])
    line = (2,[1,3,1],[1,2,1])  # F* for U_{2,s}, at s=2 and derivative
    def add_vec(out,a,m,shift):
        for i,v in enumerate(a):
            out[i+shift] += m*v
    def solve(u,j,c,t):
        r = u+j+t
        # Numerator of (1-x) times the signed recurrence of Prop. 4.6.
        f = [0]*(r+2)
        d = [0]*(r+2)
        h = [0]*(r+1)
        hd = [0]*(r+1)
        is_top = u==u_top and j==k and c==2
        def term(state,m,dm=0):
            b,v,w = state
            gap = r-b
            for out,a,z in ((f,v,m),(d,w,m),(d,v,dm)):
                if z and any(a):
                    add_vec(out,a,-z,0)
                    add_vec(out,a,z,gap+1)
            if is_top:
                for out,a,z in ((h,v,m),(hd,w,m),(hd,v,dm)):
                    if z and any(a): add_vec(out,a,z,gap)
        term(bottom,1)
        if t: term(atom,1)
        if c==2:
            term(atom,2,1)
            term(line,1)
        for v in range(1,u+1):
            nu = 1 if v==u else comb(circuit if u==u_top else u,v)
            for e in range(c+1):
                for b in range(e,j-c+e+1):
                    mult = nu*Q[c][e]*Q[j-c][b-e] << ((c-e)*(b-e)+v*(j-b))
                    key = (v,b,e,0)
                    if key!=(u,j,c,t):
                        term(states[key],mult)
                    if e==0 and (t or c==2):
                        key = (v,b,0,1)
                        if key!=(u,j,c,t):
                            term(states[key],mult if t else 2*mult,0 if t else mult)
        for a in (f,d):
            for i in range(1,len(a)): a[i]+=a[i-1]
            assert a.pop()==0
        states[u,j,c,t]=(r,f,d)
        if is_top:
            H = [[(-1)**r*(v+w) for v,w in zip(a,b)] for a,b in ((h,f),(hd,d))]
            for a in H:
                assert a.pop()==0 and a==a[::-1]
            return H
    for u in range(1,u_top+1):
        for j in range(k+1):
            for c in range(max(0,j-k+2),min(2,j)+1):
                for t in range(2 if c==0 else 1):
                    ans=solve(u,j,c,t)
                    if ans is not None: return ans

def gamma(H):
    n=len(H)-1
    a=H.copy()
    g=[]
    for i in range(n//2+1):
        g.append(a[i])
        for j in range(n-2*i+1):
            a[i+j]-=g[-1]*comb(n-2*i,j)
    assert not any(a)
    return g
'''
tmp = Path(tempfile.mkdtemp(prefix="f6_"))
(tmp/"reference.py").write_text(src)
exec(src)
print("workdir",tmp,"libraries",[(p,find_spec(p) is not None) for p in ("flint","gmpy2","numba")],
      [(p,find_library(p)) for p in ("gmp","flint")],flush=True)
for k in (2,4,8,16):
    start=perf_counter()
    H,D=pencil(k)
    A,B=map(gamma,(H,D))
    assert all(v>0 for v in A+B)
    print("k",k,"gamma degree",len(A)-1,"constant terms (s=2, slope)",A[0],B[0],
          "max coefficient bits",max(A).bit_length(),"seconds",round(perf_counter()-start,3),flush=True)
    if k==2: print("k=2 gamma pencil",A,B,flush=True)
```
