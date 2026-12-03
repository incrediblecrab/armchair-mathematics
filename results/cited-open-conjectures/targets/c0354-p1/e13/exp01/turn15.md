```python
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
import tempfile, gzip, json, time
import numpy as np

# In a zero-top branch the next diagonal a+b=s-1 is still present.
# Its traces have only three coordinates between their inner witness
# blocks. Enumerate their JOINT compatibility before taking slice bounds.
# A branch says the selected diagonal is CONTAINED in a maximal clique;
# it does not force any particular vertex of that clique to be present.
out = Path(tempfile.mkdtemp(prefix="joint-diagonal-slices17-"))
start = time.monotonic()

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))

@cache
def K(n,t):
    if not t: return 1 << n
    r,e = divmod(n-t,2)
    return (1 << e)*L(t+2*r,r)

@cache
def bench(s,p,q):
    if not min(p,q): return K(2*s+1+p+q,max(p,q))
    return 2*max(L(p+2*r,r)*L(q+2*s-2*r,s-r) for r in range(s+1))

def analytic(s,p,q):
    n=2*s+1+p+q
    if not min(p,q): return K(n,max(p,q))
    if min(p,q)==1: return K(n-1,max(p,q))
    return min(K(n,p+q),(K(n,p)*K(n,q)) >> n)

def singles(s,m,B):
    result=B.copy()
    for r in range(s+1):
        t=s-r
        X=range(2*r,m+2*r+1)
        Y=range(2*t+1,m+2*t+2)
        h=np.outer([L(x,r) for x in X],[L(y,t) for y in Y])
        for i in range(r+1):
            h+=np.maximum(np.outer([C(x-1,i-1) for x in X],[C(y,t+1) for y in Y]),
                          np.outer([C(x,i) for x in X],[C(y-1,t) for y in Y]))
        h[:max(2,r),:]=0
        h[:,:max(2,t)]=0
        result=np.maximum(result,np.maximum(h,h.T))
    return result

def members(bit):
    while bit:
        lo=bit&-bit
        yield lo.bit_length()-1
        bit-=lo

def diag(s,pre,peak):
    d=2*s+1
    verts=[]
    for a in range(s):
        b=s-1-a
        good=(peak>=2*a)&(peak>=2*pre[-1]+2*b-d)
        verts.extend((a,int(v)) for v in np.flatnonzero(good))
    a,v=np.array(verts).T
    b=s-1-a
    ranks=pre[-1,v]
    prefs=pre[:,v]
    js=np.arange(d+1)[:,None]
    closed=[]
    for i in range(len(v)):
        pk=np.max(prefs+prefs[:,i,None]-js,axis=0)
        ok=pk>=np.maximum(a+a[i],ranks+ranks[i]+b+b[i]-d)
        assert ok[i]
        closed.append(int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little"))
    twins={}
    for i,bits in enumerate(closed): twins.setdefault(bits,[]).append(i)
    groups=list(twins.values())
    adj=[sum(1<<j for j,g in enumerate(groups) if m&(1<<g[0])) ^ (1<<i)
         for i,m in enumerate(twins)]
    mass=[np.bincount(a[g],minlength=s).astype(int).tolist() for g in groups]
    cl=[]
    def visit(R,P,X):
        if not P:
            if not X: cl.append(R)
            return
        pivot=max(members(P|X),key=lambda j:(P&adj[j]).bit_count())
        for j in members(P & ~adj[pivot]):
            visit(R|(1<<j),P&adj[j],X&adj[j])
            P^=1<<j
            X|=1<<j
    visit(0,(1<<len(groups))-1,0)
    hist=set()
    for bits in cl:
        h=[0]*s
        for g in members(bits):
            for i,n in enumerate(mass[g]): h[i]+=n
        hist.add(tuple(h))
    pareto=[]
    for h in sorted(hist,key=sum,reverse=True):
        if not any(all(x<=y for x,y in zip(h,j)) for j in pareto): pareto.append(h)
    assert all(any(all(x<=y for x,y in zip(h,j)) for j in pareto) for h in hist)
    assert set(pareto)=={h[::-1] for h in pareto}
    cert={"verts":verts,"twins":groups,"maximal_cliques_hex":[hex(x) for x in cl],
          "pareto":pareto}
    print("slack",d,"diagonal vertices/twins/maximal cliques/Pareto histograms",
          len(v),len(groups),len(cl),len(pareto),flush=True)
    return pareto,cert

M={}; arrays={}; graphs={}
for s in range(9):
    d,m=2*s+1,91-s
    B=np.array([[bench(s,p,q) for q in range(m+1)] for p in range(m+1)],
               dtype=np.int64)
    R=np.array([[min(1<<60,analytic(s,p,q)) for q in range(m+1)] for p in range(m+1)],
               dtype=np.int64)
    S=singles(s,m,B)
    assert np.array_equal(S,B)
    H=np.zeros((s+1,s+1),dtype=np.int64)
    masks=np.arange(1<<d,dtype=np.int32)
    pre=np.zeros((d+1,len(masks)),dtype=np.int16)
    peak=pre[0].copy()
    for j in range(1,d+1):
        pre[j]=pre[j-1]+((masks>>(j-1))&1)
        np.maximum(peak,2*pre[j]-j,out=peak)
    for a in range(s):
        for b in range(s-a):
            h=K(d,2*max(a,b)) if min(a,b)==0 else int(M[s-a-b][2*a,2*b])
            H[a,b]=min(h,int(np.count_nonzero((peak>=2*a)&(peak>=2*pre[-1]+2*b-d))))
    T=np.array([[C(x,k) for k in range(s+1)] for x in range(m+1)],dtype=np.int64)
    assert int(np.max(H,initial=0)) < 2**31
    assert sum(C(m,a)*C(m,b)*int(H[a,b]) for a in range(s+1)
               for b in range(s+1))<2**60
    if not s:
        M[s]=B.copy()
        arrays[f"M{s}"]=M[s]
        continue
    hist,graphs[s]=diag(s,pre,peak)
    def tree(h):
        f={}
        for k in range(s,-1,-1):
            for u in range(k+1):
                v=k-u
                nx,ny=m-u+1,m-v+1
                tab=T[:nx,:s+1-u]@h[u:,v:]@T[:ny,:s+1-v].T
                if k<s:
                    rhs=M[s-k][2*u:2*u+nx,2*v:2*v+ny] if k else R
                    tab=np.minimum(tab,rhs)
                    left,right=f[u+1,v],f[u,v+1]
                    ds=np.zeros_like(tab)
                    ds[:,1:]=np.cumsum(right,axis=1,dtype=np.int64)
                    assert np.all(ds>=0)
                    for x in range(nx):
                        if x: tab[x]=np.minimum(tab[x],tab[x-1]+left[x-1])
                        tab[x]=ds[x]+np.minimum.accumulate(tab[x]-ds[x])
                f[u,v]=tab
        return f[0,0]
    unconditioned=tree(H)
    z=np.zeros_like(B)
    for counts in hist:
        h=H.copy()
        for a,k in enumerate(counts): h[a,s-1-a]=min(h[a,s-1-a],k)
        # Reversed histograms give transposed answer. Always process a
        # complete orientation pair, even if a time budget approaches.
        if counts>counts[::-1]: continue
        if time.monotonic()-start<225:
            ans=tree(h)
        else:
            ans=np.minimum(unconditioned,T@h@T.T)
        z=np.maximum(z,np.maximum(ans,ans.T))
    M[s]=np.minimum(R,np.maximum(B,z))
    assert np.array_equal(M[s],M[s].T) and np.all(M[s]>=B)
    domain=np.triu(np.ones(B.shape,dtype=bool));domain[:2]=False
    print("q limit",m,"zero-top live pairs, separate vs joint diagonal trees",
          int(np.count_nonzero(domain&(unconditioned>B))),
          int(np.count_nonzero(domain&(z>B))),"elapsed",round(time.monotonic()-start,1),
          flush=True)
    for key,v in (("M",M[s]),("Z",z),("H",H),("B",B)): arrays[f"{key}{s}"]=v

live=[(p,q) for q in range(2,84) for p in range(2,q+1) if M[8][p,q]>B[p,q]]
print("Full rectangle: certified products",3403-len(live),"residual",len(live),
      "largest surviving q",max((q for p,q in live),default=None),
      "target zero-top upper",int(z[4,4]),"target B",int(B[4,4]),flush=True)
print("Target feasible diagonal-(a+b=7) maximal count profiles (C34,C43):",
      sorted({(x[3],x[4]) for x in hist
              if not any(y[3]>=x[3] and y[4]>=x[4] and
                         (y[3],y[4])!=(x[3],x[4]) for y in hist)}))
with gzip.open(out/"trace-cliques.json.gz","wt") as f: json.dump(graphs,f,separators=(",",":"))
np.savez_compressed(out/"dual-tables.npz",**arrays)
(out/"residual.json").write_text(json.dumps(live,separators=(",",":")))
print("Archive",str(out))
```
