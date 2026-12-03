```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Rank-five residual simplex, all capacities three. Test every rank-seven
# lift with two private full tips e6,e7, eight full core sites in F5^5,
# and the simplex shifted by e6+e7. In a 20-full/10-residual witness
# neither tip may contribute: pair each to a different core singleton.
# The other six core sites are matched in three pairs.
V = np.array(list(product(range(5), repeat=2)), dtype=np.int16)
gl = []
for a,b,c,d in product(range(5), repeat=4):
    if (a*d-b*c)%5:
        B = V @ np.array([[a,b],[c,d]], dtype=np.int16) % 5
        gl.append(5*B[:,0]+B[:,1])
gl = np.array(gl)
assert gl.shape == (480,25)

# Eight distinct affinely spanning core sites in dimension five have a
# two-dimensional affine-relation space. Its 2x8 Gale matrix has column
# sum zero, and its unordered columns classify the support up to GL(2,5).
seen=set()
cores=[]
for prefix in combinations_with_replacement(range(25),7):
    x = -sum(i//5 for i in prefix)%5
    y = -sum(i%5 for i in prefix)%5
    last=5*x+y
    if last<prefix[-1]:
        continue
    g=prefix+(last,)
    if g in seen:
        continue
    seen.update(map(tuple,np.sort(gl[:,g],axis=1).tolist()))
    G=V[list(g)]
    rel=(V[1:]@G.T)%5
    if (rel==0).all(axis=1).any() or (rel.sum(axis=1)==5).any():
        continue
    # The second filter rejects duplicate sites as well as all full-core 5-sums.
    cores.append(g)
print("N5-free unordered affine core classes:",len(cores),flush=True)
del seen

def matches(t):
    if not t:
        yield ()
    else:
        for i in range(1,len(t)):
            for rem in matches(t[1:i]+t[i+1:]):
                yield ((t[0],t[i]),)+rem

edges=list(combinations(range(8),2))
rows=[]
sing=[]
for i,j in edges:
    for m in matches(tuple(t for t in range(8) if t!=i and t!=j)):
        rows.append([edges.index(e) for e in m])
        sing.append((i,j))
rows=np.array(rows)
sing=np.array(sing)
assert len(rows)==420
Q=np.array([v for v in product(range(5),repeat=5)
            if any(v) and next(t for t in v if t)==1],dtype=np.int16)

# Every missed target in a rank-two projection of the six triples must
# miss a scalar residue at an isolated simplex vertex. Verify this exact
# stronger characterization, not just incidence with five collinear sites.
def image(P,d):
    if len(P)==6:
        if d==2: yield P
        return
    opts=([(v,2) for v in product(range(5),repeat=2)] if d==2 else
          [((v,0),1) for v in range(5)]+[((0,1),2)] if d==1 else
          [((0,0),0),((1,0),1)])
    for v,e in opts: yield from image(P+(v,),e)
P=np.array(list(image(((0,0),),0)),dtype=np.int16)
C=np.array([t for t in product(range(4),repeat=6) if sum(t)==10],dtype=np.int16)
bits=1<<np.arange(25,dtype=np.int32)
directions=np.array([[1,0]]+[[i,1] for i in range(5)],dtype=np.int16)
target_forms=V@directions.T%5
holes=0
for k in range(0,len(P),128):
    p=P[k:k+128]
    s=(C@p)%5
    hit=np.bitwise_or.reduce(bits[5*s[:,:,0]+s[:,:,1]],axis=1)
    actual=(hit[:,None]&bits)==0
    predicted=np.zeros_like(actual)
    f=(p@directions.T)%5
    for i in range(6):
        other=np.delete(f,i,axis=1)
        z=other[:,0,:]
        isolated=(other==z[:,None,:]).all(axis=1)&(f[:,i,:]!=z)
        predicted|=(isolated[:,None,:] &
                    (target_forms[None,:,:]==(4*(f[:,i,:]-z)%5)[:,None,:])).any(axis=2)
    assert np.array_equal(actual,predicted)
    holes+=int(actual.sum())
print("rank-two projection holes checked against isolated-vertex scalar rule:",holes,flush=True)

H=Counter()
examples=[]
for g in cores:
    G=V[list(g)]
    i,j=next((i,j) for i,j in combinations(range(1,8),2)
             if (int(G[i,0])*int(G[j,1])-int(G[i,1])*int(G[j,0]))%5)
    free=[t for t in range(1,8) if t not in (i,j)]
    a,b=map(int,G[i]); c,d=map(int,G[j])
    inv=pow((a*d-b*c)%5,-1,5)
    B=np.zeros((len(Q),8),dtype=np.int16)
    B[:,free]=Q
    B[:,[i,j]]=(-(Q@G[free])@np.array([[d,-b],[-c,a]])*inv)%5
    assert not (B@G%5).any()
    eq=(B[:,np.array(edges)[:,0]]==B[:,np.array(edges)[:,1]]).T
    mono=eq[rows[:,0]]&eq[rows[:,1]]&eq[rows[:,2]]
    # In dimension five three independent differences have exactly six
    # annihilating projective forms. Both tip differences then add rank.
    good=mono.sum(axis=1)==6
    m=mono[good]
    u,v=sing[good].T
    # Required isolated barycentric count is (sum_core B+B_u+B_v)/2.
    # A nonzero value fixes the unique scale of B making this count four.
    val=(3*(B.sum(axis=1)[None,:]+B[:,u].T+B[:,v].T))%5
    rr,ff=np.where(m&(val!=0))
    labels=4*ff+val[rr,ff]-1
    n=len(m)
    freq=np.bincount(labels,minlength=4*len(Q))
    if np.sort(freq)[-6:].sum()<n:
        H['top-six bound excludes']+=1
        continue
    masks={}
    opts=[[] for _ in range(n)]
    for r,f in zip(rr.tolist(),labels.tolist()):
        masks[f]=masks.get(f,0)|(1<<r)
        opts[r].append(f)
    order=sorted(range(n),key=lambda r:(len(opts[r]),sum(freq[f] for f in opts[r])))
    def cover(left,k):
        if not left: return ()
        if not k: return None
        r=next(r for r in order if left>>r&1)
        for f in sorted(opts[r],key=lambda f:-freq[f]):
            tail=left & ~masks[f]
            if tail and ((k-1)*int(freq.max())<tail.bit_count()): continue
            ans=cover(tail,k-1)
            if ans is not None: return (f,)+ans
        return None
    sol=cover((1<<n)-1,6)
    if sol is None:
        H['exact six-cover search excludes']+=1
    else:
        H['relaxed covers exist']+=1
        if len(examples)<5:
            examples.append((g,n,sol))
print("Exhaustive two-tip/simplex switch screen:",dict(H),
      "first unresolved (Gale columns encoded 5x+y, eligible matchings, scaled forms):",
      examples,flush=True)
```
