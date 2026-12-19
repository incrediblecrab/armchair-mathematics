```python
import tempfile, pathlib, sys, importlib.util
work = pathlib.Path(tempfile.mkdtemp(prefix="schett_switch_"))
source = r'''
from functools import lru_cache
from math import comb, gcd
from collections import Counter
import numpy as np

# Index H by (k,I), where k=I+J. Insertion never decreases k.
def idx(k,I):
    return k*(k+1)//2+I

@lru_cache(None)
def coordinates(K):
    k = np.repeat(np.arange(K+1, dtype=np.int64), np.arange(1,K+2))
    I = np.arange(len(k), dtype=np.int64)-idx(k,0)
    return k,I

CH = np.array([[comb(h,j) if h>=j else 0 for h in range(330)]
               for j in range(6)], dtype=np.int64)

@lru_cache(48)
def stencil(N,r,K):
    n,p = divmod(N,2)
    k,I = coordinates(min(n,K))
    e,f,g = 2*I+1-p, 2*(k-I)+p, 2*(n-k)+p
    shifts = []
    # Mark splits of x,y,z by separate variables, then apply multivariate
    # Lagrange inversion to X=x+u_x YZ and its cyclic companions.
    # The Jacobian determinant is 1-hx*hy-hy*hz-hz*hx-2*hx*hy*hz,
    # where hx=(X-x)/X, and similarly for y,z.
    for a in range(r+1):
        for b in range(r-a+1):
            c = r-a-b
            I1 = I+(1-p+r)//2-a
            k1 = k+c
            ok = ((I1>=0)&(I1<=k1)&(k1<=K)&(k1<=(N+r)//2))
            src = np.flatnonzero(ok)
            if not len(src):
                continue
            dst = idx(k1[src],I1[src])
            B,S = [],[]
            for E,h in ((e,a),(f,b),(g,c)):
                top = E[src]+r-h
                B.append(CH[h,top])
                S.append(CH[h-1,top-1] if h else 0)
            x,y,z = B
            u,v,w = S
            wt = x*y*z-u*v*z-x*v*w-u*y*w-2*u*v*w
            assert np.all(wt>=0)
            nz = wt!=0
            shifts.append((src[nz],dst[nz],wt[nz].astype(object)))
    return shifts

def insert(H,N,r,K):
    D = min((N+r)//2,K)
    out = np.zeros(idx(D+1,0), dtype=object)
    for src,dst,wt in stencil(N,r,K):
        out[dst] += H[src]*wt
    return out

def switches(L):
    for b in range(1,L+1):
        for a in range(L+1):
            yield (2,)*L+(5,)*a+(3,)*b+(5,)*(L-a)
        yield (3,)*b+(5,)*L+(2,)*L

def gamma_Q(c,d):
    g = []
    for j,C in enumerate(c):
        g.append(C-sum(g[h]*comb(d-2*h,j-h) for h in range(j)))
    return [v*(-1)**j for j,v in enumerate(g)]  # descending

def bound2(q):
    # All roots have modulus strictly less than 2**bound2(q).
    b = abs(q[0]).bit_length()
    return 1+max(-(-(abs(v).bit_length()-b+1)//j)
                 for j,v in enumerate(q[1:],1) if v)

def sign_at(q,num,den):
    assert den>0 and den&(den-1)==0
    shift = den.bit_length()-1
    v = q[0]
    for j,a in enumerate(q[1:],1):
        v = v*num+(a<<(j*shift))
    return (v>0)-(v<0)

def mesh(q):
    if not q[0] or not q[-1]:
        return None
    m = len(q)-1
    lo,hi = -bound2(q[::-1]),bound2(q)
    for bits in range(8):
        D = 1<<bits
        points = [(0,1)]
        prev = (q[-1]>0)-(q[-1]<0)
        for e in range(lo,hi):
            for h in range(D,2*D):
                n,b = h<<max(e,0),D<<max(-e,0)
                g = gcd(n,b)
                n,b = n//g,b//g
                s = sign_at(q,n,b)
                if s and s!=prev:
                    points.append((n,b))
                    prev=s
        n,b = 1<<max(hi,0),1<<max(-hi,0)
        s = sign_at(q,n,b)
        assert s == ((q[0]>0)-(q[0]<0))
        if s!=prev:
            points.append((n,b))
        if len(points)==m+1:
            return points
    return None

def whole_sturm(P):
    from sympy import Poly, symbols, ZZ
    t = symbols("t")
    f = Poly.from_list(P[::-1],t,domain=ZZ).sqf_part()
    seq = [f,f.diff()]
    while seq[-1].degree()>0:
        A,B = seq[-2:]
        R = A.prem(B)
        assert not R.is_zero
        correction = -1 if B.LC()>0 or (A.degree()-B.degree()+1)%2==0 else 1
        seq.append((R*correction).primitive()[1])
    def changes(negative):
        signs = [(1 if p.LC()>0 else -1)*(-1 if negative and p.degree()%2 else 1)
                 for p in seq]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return f.degree(),changes(True),changes(False)

def direct(alpha):
    from itertools import permutations
    labels = tuple(i+1 for i,r in enumerate(alpha) for _ in range(r))
    perms = set(permutations(labels))
    ans = Counter()
    def visit(depth):
        if len(depth)<=len(labels):
            for h in range(1,depth[-1]+2):
                visit(depth+[h])
            return
        par = [max(j for j in range(v) if depth[j]==depth[v]-1)
               for v in range(1,len(depth))]
        kids = [[v for v,p in enumerate(par,1) if p==u] for u in range(len(depth))]
        for word in perms:
            w = (0,)+word
            if any(w[p]>w[v] for v,p in enumerate(par,1)):
                continue
            if any(w[a]>w[b] for ch in kids for a,b in zip(ch,ch[1:])):
                continue
            ee,oe = [sum(len(ch)%2==0 and depth[v]%2==s
                         for v,ch in enumerate(kids)) for s in (0,1)]
            ans[ee//2,oe//2] += 1
    visit([0])
    return ans

def check_small():
    for alpha in [(2,3),(3,2),(2,2,1),(3,3)]:
        H,N = np.array([1],dtype=object),0
        K=sum(alpha)//2
        for r in alpha:
            H=insert(H,N,r,K)
            N+=r
        got=Counter({(I,k-I):H[idx(k,I)] for k in range(K+1) for I in range(k+1)})
        assert got==direct(alpha),alpha

def run(L, unresolved=True, compositions=None):
    todo,cap,children = {},{},{}
    for alpha in (switches(L) if compositions is None else compositions):
        n=sum(alpha)//2
        rows=[i for i in range(3) if not unresolved or (n-i)//2>8]
        if not rows:
            continue
        todo[alpha]=rows
        K=max(i+(n-i)//2 for i in rows)
        for h in range(len(alpha)+1):
            p=alpha[:h]
            cap[p]=max(cap.get(p,0),K)
            if h<len(alpha):
                children.setdefault(p,set()).add(alpha[h])
    stats=Counter()
    by_degree=Counter()
    def walk(p,H,N):
        if p in todo:
            for i in todo[p]:
                d=N//2-i
                m=d//2
                c=[int(H[idx(i+j,i)]) for j in range(m+1)]
                P=c+(c[::-1] if d%2 else c[-2::-1])
                assert len(P)==d+1 and c[0]>0
                q=gamma_Q(c,d)
                pts=mesh(q)
                if pts is None:
                    deg,vm,vp=whole_sturm(P)
                    print("STURM",p,i,deg,vm,vp,flush=True)
                    if vm-vp<deg:
                        print("COUNTEREXAMPLE ascending P =",P,flush=True)
                        raise ArithmeticError("certified nonreal roots")
                    stats["sturm_rows"]+=1
                else:
                    stats["mesh_rows"]+=1
                    stats["positive_Q_intervals"]+=m
                    stats["simple_negative_P_zeros"]+=d
                by_degree[d]+=1
                if L==4 and p==(2,)*4+(5,)*2+(3,)*4+(5,)*2 and i==0:
                    print("EXAMPLE",p,i,"low half P",c,"Q sign points",pts,flush=True)
        for r in sorted(children.get(p,())):
            child=p+(r,)
            walk(child,insert(H,N,r,cap[child]),N+r)
    if todo:
        walk((),np.array([1],dtype=object),0)
    print("RESULT L",L,"compositions",len(todo),"rows",sum(by_degree.values()),
          "degree_histogram",sorted(by_degree.items()),"certificates",dict(stats),flush=True)
'''
(work/"switch_search.py").write_text(source)
sys.path.insert(0,str(work))
import switch_search as S
print("WORK",str(work),"optional arithmetic",
      {p:bool(importlib.util.find_spec(p)) for p in ("flint","gmpy2","numba")},flush=True)
S.check_small()
print("Literal tree counts agree on four small compositions.",flush=True)
S.run(4)
S.run(8)
```
