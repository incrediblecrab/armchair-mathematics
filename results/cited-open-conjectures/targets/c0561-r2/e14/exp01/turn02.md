```python
from pathlib import Path
wdir = Path("/home/runner/work/_temp/w/sperner43332-bm0mvu4h")
src = r'''
from base import *
from scipy.sparse.csgraph import maximum_flow, breadth_first_order
from functools import reduce
from operator import and_, or_
from time import monotonic

ALL=(1<<N)-1
def mask(ids): return sum(1<<int(i) for i in ids)
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def vector(m):
    return np.unpackbits(np.frombuffer(m.to_bytes((N+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:N].astype(np.int32)
X=np.array(P,dtype=np.int8)
comp=[mask(np.flatnonzero(np.all(X>=x,axis=1)|np.all(X<=x,axis=1))) for x in X]
levels=[[mask(np.flatnonzero(X[:,j]==v)) for v in range(a+1)] for j,a in enumerate(c)]
ints=[{(l,h):reduce(or_,L[l:h+1]) for l in range(len(L)) for h in range(l,len(L))} for L in levels]
probes=[p for p in P if sum(p)==7]
def traces(p):
    return [reduce(and_,(I[v,v+a-b] for I,v,a,b in zip(ints,t,c,p))) for t in box(p)]
TR=[traces(p) for p in probes]
def shattered(f):
    return [i for i,T in enumerate(TR) if all(f&t for t in T)]
perms=[]
for perm in permutations((1,2,3)):
    for flip in range(2):
        def trans(x):
            z=(x[0],*(x[j] for j in perm),x[4])
            return tuple(a-v for a,v in zip(c,z)) if flip else z
        perms.append([idx[trans(x)] for x in P])
def orbit(f): return {mask(pm[i] for i in bits(f)) for pm in perms}

# A unit of matching flow links a left profile to a STRICTLY greater right
# profile via a directed grid. Capacities W implement weighted Dilworth.
srcnode=3*N; dstnode=srcnode+1
rr=[]; cc=[]; vals=[]
def edge(i,j,q): rr.append(i); cc.append(j); vals.append(q)
for i,x in enumerate(P):
    edge(srcnode,i,1); edge(N+i,dstnode,1); edge(2*N+i,N+i,10**8)
    for k in range(5):
        if x[k]<c[k]:
            j=idx[x[:k]+(x[k]+1,)+x[k+1:]]
            edge(i,2*N+j,10**8); edge(2*N+i,2*N+j,10**8)
net=sparse.csr_matrix((vals,(rr,cc)),shape=(dstnode+1,dstnode+1),dtype=np.int32)
srcpos=np.arange(net.indptr[srcnode],net.indptr[srcnode+1])
assert np.array_equal(net.indices[srcpos],np.arange(N))
dstpos=net.indptr[N:2*N]
assert np.all(net.indices[dstpos]==dstnode)
def width(av,weights=W,witness=False):
    a=vector(av)*weights
    assert a.min()>=0 and a.sum()<10**8
    net.data[srcpos]=net.data[dstpos]=a
    flow=maximum_flow(net,srcnode,dstnode)
    value=int(a.sum()-flow.flow_value)
    if not witness: return value
    residual=net-flow.flow
    residual.eliminate_zeros()
    seen=np.zeros(dstnode+1,dtype=bool)
    seen[breadth_first_order(residual,srcnode,return_predecessors=False)]=1
    ids=np.flatnonzero(seen[:N]&~seen[N:2*N]&(a>0))
    assert a[ids].sum()==value
    f=mask(ids)
    assert all((comp[i]&f)==1<<i for i in ids.tolist())
    return value,f
def fix(av,region,f):
    return av & ~(region | reduce(or_,(comp[i] for i in bits(f)),0)) | f
def rootlist():
    ids,ofs=center_antichains((1,1,1,1,1))
    region=mask(ids); visited=set(); roots=[]
    for o in ofs:
        f=mask(o)
        if f in visited: continue
        O=orbit(f); visited.update(O)
        roots.append((f,fix(ALL,region,f),len(O)))
    assert len(visited)==len(ofs)
    return roots
if __name__=="__main__":
    start=monotonic()
    assert width(ALL,witness=True)[0]==comb(15,7)
    tab=Counter(); alive=[]
    for j,(f,av,mul) in enumerate(rootlist()):
        k=f.bit_count()
        if shattered(f): tab[k,"center shatters"]+=mul; continue
        val,g=width(av,witness=True)
        if val>=5006:
            alive.append((j,[P[i] for i in bits(f)],mul,val,len(shattered(g))))
            tab[k,"wide"]+=mul
        else: tab[k,"closed"]+=mul
    print("labeled center counts",sorted(tab.items()))
    print("surviving orbit count",len(alive),"of",len(rootlist()))
    for a in alive: print("orbit, center, multiplicity, exact width, shattered probes of maximizer:",a)
    print("seconds",round(monotonic()-start,2))
'''
(wdir/"search.py").write_text(src)
import sys
sys.path.insert(0,str(wdir))
exec(compile(src,"search.py","exec"))
```
