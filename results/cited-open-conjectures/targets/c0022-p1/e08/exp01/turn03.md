```python
from collections import Counter
from functools import lru_cache
from math import prod
import numpy as np
import sympy as S
import networkx as nx

# Expand the half-graph catalogue by taking *every* union of distance
# relations of each seed, retaining a union only if its graph is DR.
# This includes metric fusions, not just alternative P-polynomial orderings.
seeds = {}
def seed(name, b, c):
    b, c = tuple(b), tuple(c)
    assert len(b) == len(c) and c[0] == 1
    seeds.setdefault((b,c), name)

qs = (2,3,4,5,7,8,9,11,13,16,19,23,25,27,29,31,32)
for q in qs:
    # Point graphs of classical generalized quadrangles, split/twisted
    # hexagons, and Ree-Tits octagons, including their duals.
    orders = [(2,q,q),(2,q,q*q),(2,q*q,q**3),(3,q,q),(3,q,q**3)]
    if q in (2,8,32):
        orders.append((4,q,q*q))
    for m,s,t in orders:
        for s,t in ((s,t),(t,s)):
            seed(f"GP({2*m};{s},{t})",[s*(t+1)]+[s*t]*(m-1),
                 [1]*(m-1)+[t+1])
    # Line graphs of incidence graphs of equal-order generalized polygons.
    for n in (3,4,6):
        seed(f"flags({n};{q})",[2*q]+[q]*(n-1),[1]*(n-1)+[2])
    for n in (3,4,6):
        seed(f"incidence({n};{q})",[q+1]+[q]*(n-1),[1]*(n-1)+[q+1])

for name,b,c in [
    ("binary Golay",[23,22,21],[1,2,3]),
    ("extended binary Golay",[24,23,22,21],[1,2,3,24]),
    ("Golay double",[23,22,21,20,3,2,1],[1,2,3,20,21,22,23]),
    ("truncated Golay double",[22,21,20,16,6,2,1],[1,2,6,16,20,21,22]),
    ("shortened Golay",[22,21,20,3,2,1],[1,2,3,20,21,22]),
    ("Higman-Sims double",[22,21,16,6,1],[1,6,16,21,22]),
    ("Sylvester",[5,4,2],[1,1,4]),
    ("Wells",[5,4,1,1],[1,1,4,5]),
    ("Biggs-Smith",[3,2,2,2,1,1,1],[1,1,1,1,1,1,3]),
    ("Coxeter",[3,2,2,1],[1,1,1,2]),
    ("Perkel",[6,5,2],[1,1,3]),
    ("Foster",[3,2,2,2,2,1,1,1],[1,1,1,1,2,2,2,3]),
]:
    seed(name,b,c)

# Here realization and the input array itself are checked from graph edges.
for fn in ("dodecahedral_graph","icosahedral_graph","desargues_graph",
           "heawood_graph","pappus_graph","tutte_coxeter_graph",
           "moebius_kantor_graph","hoffman_singleton_graph"):
    if not hasattr(nx,fn):
        continue
    G=getattr(nx,fn)()
    rows={}
    ok=True
    for v in G:
        ds=nx.single_source_shortest_path_length(G,v)
        for w,i in ds.items():
            a=(sum(ds[z]==i-1 for z in G[w]),sum(ds[z]==i+1 for z in G[w]))
            if rows.setdefault(i,a)!=a:
                ok=False
                break
        if not ok: break
    if ok:
        m=max(rows)
        seed(fn,[rows[i][1] for i in range(m)],[rows[i][0] for i in range(1,m+1)])

def radial(b,c):
    m=len(b); K=b[0]
    B=b+(0,); C=(0,)+c
    A=np.zeros((m+1,m+1),dtype=object)
    for i in range(m+1):
        A[i,i]=K-B[i]-C[i]
        if i<m: A[i,i+1]=B[i]
        if i: A[i,i-1]=C[i]
    P=[np.eye(m+1,dtype=int).astype(object),A]
    for i in range(1,m):
        M=A@P[-1]-A[i,i]*P[-1]-B[i-1]*P[-2]
        assert not np.any(M%C[i+1])
        P.append(M//C[i+1])
    assert all(min(M.flat)>=0 for M in P)
    return P

def fusion(rows):
    unseen=set(range(1,len(rows)))
    prev=set(); cur={0}; b=[]; c=[]
    while True:
        nxt={j for j in unseen if any(rows[i][j] for i in cur)}
        profiles={(sum(rows[i][j] for j in prev),sum(rows[i][j] for j in nxt)) for i in cur}
        if len(profiles)!=1: return
        back,fwd=profiles.pop()
        if prev: c.append(back)
        if not nxt:
            if not unseen and len(b)>=2: return tuple(b),tuple(c)
            return
        b.append(fwd)
        unseen-=nxt; prev,cur=cur,nxt

catalog=dict(seeds)
fusion_counts=Counter()
for (b,c),name in seeds.items():
    P=radial(b,c); M=0*P[0]; old=0
    for n in range(1,1<<len(b)):
        mask=n^(n>>1)
        bit=mask^old; j=bit.bit_length()
        M=M+P[j] if mask&bit else M-P[j]
        old=mask
        fusion_counts["relation unions"]+=1
        H=fusion(M.tolist())
        if H is not None:
            fusion_counts["connected DR, diameter>=2"]+=1
            catalog.setdefault(H,f"{name}, relations {tuple(i+1 for i in range(len(b)) if mask>>i&1)}")

# A distance-two relation of a bipartite seed has two components.
# Each is a realized half; also include its connected DR metric fusions.
halves={}
for (b,c),name in seeds.items():
    m=len(b); k=b[0]
    if m<4 or any(s+t!=k for s,t in zip(b+(0,),(0,)+c)): continue
    h=m//2; t=c[1]
    nums=[b[2*j]*b[2*j+1] for j in range(h)]
    dens=[c[2*j-2]*c[2*j-1] for j in range(1,h+1)]
    assert not any(v%t for v in nums+dens)
    H=tuple(v//t for v in nums),tuple(v//t for v in dens)
    halves.setdefault(H,"half of "+name)
for (b,c),name in halves.items():
    catalog.setdefault((b,c),name)
    P=radial(b,c)
    for mask in range(1,1<<len(b)):
        M=sum((P[i+1] for i in range(len(b)) if mask>>i&1),0*P[0])
        H=fusion(M.tolist())
        if H is not None:
            catalog.setdefault(H,f"{name}, relation mask {mask}")

@lru_cache(None)
def ks(K):
    # A noncomplete connected H has an induced P3, hence eta_min<-1,
    # so k<=K. Solve k(k-1)=0 mod K by prime-power CRT.
    rs=[0]
    for p,a in S.factorint(K).items():
        h=int(p**a); v=K//h*pow(K//h,-1,h)
        rs += [(r+v)%K for r in rs]
    return sorted(K if r==0 else r for r in rs if r!=1)

def psd(b,c,k,t):
    # Sylvester minors of the symmetric Jacobi matrix kI+tL_H.
    B=b+(0,); C=(0,)+c
    f,g=1,k
    for j in range(1,len(B)):
        f,g=g,(k+t*(b[0]-B[j]-C[j]))*g-t*t*B[j-1]*C[j]*f
        if g<0 or (g==0 and j!=len(b)): return False
    return True

def reconstruct(b,c,k,t):
    C=[0,1]
    for j in range(1,len(b)+1):
        v,r=divmod(t*c[j-1],C[-1])
        if r or not C[-1]<=v<=k: return
        C.append(v)
        if v==k: return C if j==len(b) else None
        w,r=divmod(t*(b+(0,))[j],k-v)
        if r or not v<=k-w<=k: return
        C.append(k-w)
        if not w: return C if j==len(b) else None

x=S.Symbol('x')
X=S.Poly(x,x)
def compare_all(C):
    k=C[-1]; d=len(C)-1
    p=[S.Poly(1,x),X]; scale=[1,k]
    for i in range(1,d+1):
        p.append(X*p[-1]-C[i]*(k-C[i-1])*p[-2])
        if i<d: scale.append(scale[-1]*(k-C[i]))
    char=p.pop()
    (lo,hi),mult=char.intervals(eps=S.Rational(1,32))[-2]
    assert mult==1
    if lo==hi: factor=X-lo
    else:
        factor=next(f for f,e in char.factor_list()[1] if f.eval(lo)*f.eval(hi)<0)
    def sign_at(q):
        nonlocal lo,hi
        if lo==hi: return int(S.sign(q.eval(lo)))
        q=q.rem(factor)
        if q.is_zero: return 0
        while True:
            # Horner interval evaluation; no numerical root approximation.
            a=b=0
            for z in q.all_coeffs():
                corners=(a*lo,a*hi,b*lo,b*hi)
                a,b=min(corners)+z,max(corners)+z
            if a>0: return 1
            if b<0: return -1
            lo,hi=factor.refine_root(lo,hi,steps=6)
    D=[S.Poly(s,x)-f for f,s in zip(p,scale)]
    def cmp(i,e):
        return sign_at(i*i*scale[i]*D[e]-e*e*scale[e]*D[i])
    return cmp(d,d-1),[(i,cmp(i,d-1),cmp(i,d)) for i in range(d//2+1,d-1)]

counts=Counter(); pairs=Counter(); winners=Counter(); hits=[]; controls=[]
for (b,c),name in catalog.items():
    K=b[0]
    for k in ks(K):
        t=k*(k-1)//K
        if not psd(b,c,k,t): continue
        counts["integral and PSD"]+=1
        C=reconstruct(b,c,k,t)
        if C is None: continue
        d=len(C)-1
        counts["reconstructed"]+=1
        winner,results=compare_all(C)
        winners[winner]+=1
        for i,p,q in results:
            pairs[p,q]+=1
            if p==q==1: hits.append((name,b,c,k,C,i))
        if winner<=0: controls.append((name,k,d,winner))
print("Seed arrays:",len(seeds),"distinct additional half inputs after fusions:",len(catalog)-len(seeds))
print("Seed unions:",dict(fusion_counts),"unique total catalogue:",len(catalog))
print("Parent tests:",dict(counts),"endpoint signs (d versus d-1):",dict(winners))
print("Interior signs against the two endpoints:",dict(pairs))
print("Endpoint exceptions:",controls[:30],"strict reversals:",hits[:30])

# Parameter-free reconstruction obstruction for entire geometric families.
# If c_2^H=1, then t=c_2<=c_3<=c_4 and c_3*c_4=t, so t=c_3=c_4=1.
# Hence K=k(k-1), b_1^H=(k-1)^2 and a_1^H=k-2.
k,s,t=S.symbols("k s t")
a1=S.expand(k*(k-1)-1-(k-1)**2)
assert a1==k-2
print("c_2^H=1 forces parent c2=c3=c4=1, K=k(k-1), a1^H=",a1)
print("For thick GP point halves (diameter>=3), a1=s-1 gives k=s+1;",
      "K mismatch =",S.factor((s+1)*s-s*(t+1)))
print("For flag halves of order q=s and diameter>=3, a1=s-1 gives k=s+1;",
      "K mismatch =",S.factor((s+1)*s-2*s))
```
