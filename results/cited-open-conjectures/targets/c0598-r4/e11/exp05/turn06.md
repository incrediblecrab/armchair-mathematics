```python
import itertools as I
from collections import Counter
import numpy as np

def bit(i): return 1 << i
def ids(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def mask(js): return sum(bit(j) for j in js)
def pair(p,q): return (((((p&21)<<1)|((p&42)>>1))&q).bit_count() & 1)

# Any binary point can be carried to v=16 by a symplectic basis change.
# Outside N[v], the 30 possible points are u,u+16, 1<=u<=15.
# Test every support, with primary cops only, but BOTH copies for the robber.
def game(cops, rob, k):
    n,m=len(cops),len(rob)
    pos={q:i for i,q in enumerate(rob)}
    cl=[mask(j for j,r in enumerate(rob) if r==q or pair(q,r)) for q in rob]
    moves=[[j for j,q in enumerate(cops) if p==q or pair(p,q)] for p in cops]
    sf=np.array([((1<<m)-1)^cl[pos[p]] for p in cops],dtype=np.uint64)
    w=np.full((n,)*k,np.uint64((1<<m)-1))
    for axis in range(k):
        sh=[1]*k; sh[axis]=n; w&=sf.reshape(sh)
    rows=tuple(np.array(j) for j in zip(*I.combinations_with_replacement(range(n),k)))
    lut=np.zeros(((m+7)//8,256),dtype=np.uint64)
    for i,arr in enumerate(lut):
        for j in range(1,256):
            b=j&-j; q=8*i+b.bit_length()-1
            arr[j]=arr[j-b]|np.uint64(cl[q] if q<m else 0)
    hist=[]
    first_empty=None
    while True:
        t=w[rows]
        hist.append((int(np.count_nonzero(t)),sum(int(h).bit_count() for h in t)))
        if first_empty is None and hist[-1][0]<len(t): first_empty=len(hist)-1
        if not hist[-1][0]: break
        d=np.zeros_like(w)
        for i,arr in enumerate(lut): d|=arr[((w>>(8*i))&255).astype(np.uint8)]
        for axis in range(k):
            a=np.moveaxis(d,axis,0); o=np.empty_like(a)
            for i,nb in enumerate(moves): o[i]=np.bitwise_and.reduce(a[nb],axis=0)
            d=np.moveaxis(o,0,axis)
        new=w&d
        if np.array_equal(new,w): break
        w=new
    return hist,first_empty

U=list(range(1,16))
N=[0]+[mask(q-1 for q in U if pair(p,q)) for p in U]
trans=[[p^(h if pair(p,h) else 0) for p in U] for h in U]
assert all(sorted(t)==U and all(pair(p,q)==pair(t[p-1],t[q-1]) for p in U for q in U) for t in trans)
# Split a 15-bit mask into an 8-bit and a 7-bit lookup.
tabs=[([mask(t[j]-1 for j in ids(x)) for x in range(256)],
       [mask(t[j+8]-1 for j in ids(x)) for x in range(128)]) for t in trans]
def connected(s):
    q=s&-s; seen=q
    while q:
        more=0
        for j in ids(q): more|=N[j+1]
        q=more&s&~seen
        seen|=q
    return seen==s

todo=set(range(1,1<<15)); cnt=Counter(); rd=Counter(); exc=[]; worst=None
while todo:
    s=min(todo); todo.remove(s); stack=[s]; wt=0
    while stack:
        h=stack.pop(); wt+=1
        for lo,hi in tabs:
            q=lo[h&255]|hi[h>>8]
            if q in todo:
                todo.remove(q); stack.append(q)
    cnt['nonempty reps']+=1
    if not connected(s): continue
    cnt['connected labelled']+=wt; cnt['connected reps']+=1
    if s.bit_count()==1:
        cnt['singleton labelled']+=wt
        continue
    ps=[j+1 for j in ids(s)]
    full=ps+[p+16 for p in ps]
    hist,e=game(ps,full,2)
    if e is None:
        exc.append((ps,wt,hist,game(ps,ps,2),game(full,full,2)))
    else:
        cnt['cleared labelled']+=wt; cnt['cleared reps']+=1
        cnt['all rows clear labelled']+=wt*(hist[-1][0]==0)
        rd[e]+=wt
        if worst is None or (e,len(hist),len(ps))>worst[:3]:
            worst=(e,len(hist),len(ps),ps,hist)
print("guard v=16, quotient-support census",dict(cnt),"first empty W2 row deletion index (labelled)",sorted(rd.items()))
print("exceptions",len(exc),"details",exc[:8],"slowest clearance",worst,flush=True)

def p6count(ps):
    adj=[mask(j for j,q in enumerate(ps) if pair(p,q)) for p in ps]
    def walk(first,last,avail,k):
        if k==6: return int(first<last)
        return sum(walk(first,q,avail&~adj[last]&~bit(q),k+1) for q in ids(adj[last]&avail))
    return sum(walk(i,i,((1<<len(ps))-1)^bit(i),1) for i in range(len(ps)))

T=[3,4,5,6,11,15,16,17,18,23,24,25,26,28,29,30,32,33,34,39,40,41,42,44,45,46,48,49,50,55,56,57,58,60,61,62]
def domination(ps):
    cov=[mask(j for j,q in enumerate(ps) if p==q or pair(p,q)) for p in ps]
    for k in range(1,len(ps)+1):
        for cc in I.combinations(range(len(ps)),k):
            m=0
            for i in cc: m|=cov[i]
            if m==(1<<len(ps))-1: return [ps[i] for i in cc]
print("spanning 36-point no-dom-triple witness: induced P6",p6count(T),"minimum dominating set",domination(T),
      "exact unrestricted W1/2/3",[game(T,T,k)[0] for k in (1,2,3)],flush=True)

# Test whether the Petersen tightness benchmark actually embeds, by decomposing
# its alternating adjacency matrix into hyperbolic coordinate pairs over F_2.
vs=list(I.combinations(range(5),2))
M=np.array([[not(set(p)&set(q)) for q in vs] for p in vs],dtype=np.uint8)
gram=M.copy(); emb=[0]*10; d=0
while np.any(M):
    i,j=map(int,np.argwhere(M)[0])
    x=M[:,j].copy(); y=M[:,i].copy()
    for a in range(10): emb[a]|=(int(x[a])+2*int(y[a]))<<d
    M^=(x[:,None]*y[None,:])^(y[:,None]*x[None,:]); d+=2
print("Petersen alternating adjacency rank",d)
if d<=6:
    assert len(set(emb))==10 and 0 not in emb
    assert all(pair(p,q)==gram[i,j] for i,p in enumerate(emb) for j,q in enumerate(emb))
    print("Petersen binary vectors",emb,"induced P6",p6count(emb),"unrestricted W2/3",
          [game(emb,emb,k)[0] for k in (2,3)])
```
