```python
from functools import cache
from itertools import permutations
from collections import Counter
from math import comb
import networkx as nx, time

# Full gain-graph lifts with one joint at every vertex, over a cyclic group of order g.
# ALL simple underlying graphs through 7 vertices.  Use Newton differences to
# test the discriminant as a polynomial on all positive integer group sizes.
start=time.monotonic()
atlas=[[] for _ in range(8)]
def bit(i,j):
    if i>j:i,j=j,i
    return 1<<(j*(j-1)//2+i)
for graph in nx.graph_atlas_g():
    n=len(graph);atlas[n].append(sum(bit(i,j) for i,j in graph.edges()))
atlas[0]=[0]
canon=[{} for _ in range(7)]
for n in range(7):
    for h in atlas[n]:
        E=[(i,j) for j in range(n) for i in range(j) if h&bit(i,j)]
        for p in permutations(range(n)):
            canon[n][sum(bit(p[i],p[j]) for i,j in E)]=h

@cache
def parts(n):
    if not n:return [()]
    b=1<<(n-1);ans=[]
    for p in parts(n-1):
        ans.append(p+(b,))
        for i in range(len(p)):ans.append(p[:i]+(p[i]|b,)+p[i+1:])
    return ans
@cache
def partitions(mask):
    if not mask:return [()]
    bit0=mask&-mask;z=mask^bit0;a=z;l=[]
    while True:
        l.extend((a|bit0,)+p for p in partitions(z^a))
        if not a:break
        a=(a-1)&z
    return l

@cache
def chrom(n,h):
    # signed coefficients of chromatic polynomial, ascending degrees
    independent=[True]*(1<<n)
    for m in range(1<<n):
        independent[m]=all(not(h&bit(i,j)) for j in range(n) if m>>j&1 for i in range(j) if m>>i&1)
    w=Counter(len(p) for p in parts(n) if all(independent[u] for u in p))
    coeff=[0]*(n+1);f=[1]
    for k in range(n+1):
        for i,a in enumerate(f):coeff[i]+=w[k]*a
        f=[(f[i-1] if i else 0)-(k*f[i] if i<len(f) else 0) for i in range(len(f)+1)]
    return coeff

def prepare(n,h):
    verts=[tuple(i for i in range(n) if m>>i&1) for m in range(1<<n)]
    full=(1<<n)-1;E=[(i,j) for j in range(n) for i in range(j) if h&bit(i,j)]
    neigh=[sum(1<<j for j in range(n) if j!=i and h&bit(i,j)) for i in range(n)]
    adj=[0]*(full+1);mu=[];typ=[]
    for m,V in enumerate(verts):
        if m:adj[m]=adj[m&(m-1)]|neigh[(m&-m).bit_length()-1]
        k=len(V);s=sum(bit(i,j) for j in range(k) for i in range(j) if h&bit(V[i],V[j]))
        key=(k,h if m==full else canon[k][s])
        typ.append(key)
        mu.append(abs(chrom(*key)[1]) if k else 1)
    terms=Counter()
    for Z in range(full+1):
        for p in partitions(full^Z):
            k=len(p)
            if k==n or any(not mu[b] for b in p):continue
            u=0
            for j,b in enumerate(p):
                for i in range(j):
                    if adj[b]&p[i]:u|=bit(i,j)
            lift=n-len(verts[Z])-k;w=1
            for b in p:w*=mu[b]
            # flat multiplicity * abs(mu(0,F)), grouped by type of contraction
            for i,a in enumerate(chrom(*typ[Z])):
                if a:terms[k,canon[k][u],lift+len(verts[Z])-i]+=w*abs(a)
    totals={}
    for (k,v,i),a in terms.items():
        z=totals.setdefault((k,v),[0]*(n+1));z[i]=a
    return totals

# U = chain sum with anchored first flat 0 and a factor (x+...+x^(d-1))
# for EACH step. H* sums |mu(0,F)| U(M/F) including F=0.
L=29
us={(0,0):[(1,)]*L}
def sample(n,h):
    terms=prepare(n,h);U=[];ds=[]
    for g in range(1,L+1):
        z=[0]*n;b=[0]*n
        for key,row in terms.items():
            w=sum(a*g**i for i,a in enumerate(row) if a)
            d=n-key[0]
            for i,y in enumerate(us[key][g-1]):
                v=w*y;b[i]+=v
                for j in range(i+1,i+d):z[j]+=v
        H=[u+v for u,v in zip(z,b)]
        assert H==H[::-1] and H[0]>0
        U.append(tuple(z))
        gam=[]
        for i in range((n+1)//2):
            a=H[i];gam.append(a)
            for j in range(n-2*i):H[i+j]-=a*comb(n-1-2*i,j)
        if len(gam)==3:
            a,b,c=gam;ds.append(b*b-4*a*c)
        if len(gam)==4:
            d,c,b,a=gam;ds.append(b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d)
        if ds and ds[-1]<0:
            print("COUNTEREXAMPLE",n,h,g,gam,flush=True);raise SystemExit
    us[n,h]=U
    if not ds:return True
    D=2*n if n<7 else 4*n
    for _ in range(D+1):
        if ds[0]<0:return False
        ds=[v-u for u,v in zip(ds,ds[1:])]
    assert all(v==0 for v in ds)
    return True
for n in range(1,8):
    fail=[];num=0
    for h in atlas[n]:
        if not sample(n,h):fail.append(h)
        num+=1
        if n==7 and time.monotonic()-start>235:break
    print(n,num,"unresolved",len(fail),fail[:3],"time",round(time.monotonic()-start),flush=True)
```
