```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import numpy as np

E = [p for p in combinations(range(6), 2) if p[0]//2 != p[1]//2]
def bits(b):
    while b:
        h = b & -b
        yield h.bit_length()-1
        b ^= h

def edge(a,i,j):
    a[i] |= 1<<j
    a[j] |= 1<<i

def path(a,k):
    allv = (1<<len(a))-1
    def extend(p,avail):
        last = p[-1]
        cand = a[last]&avail
        if len(p)==k-1:
            return p+[(cand&-cand).bit_length()-1] if cand else None
        for j in bits(cand):
            z = extend(p+[j],avail & ~(a[last]|(1<<j)))
            if z: return z
    for i in range(len(a)):
        z = extend([i],allv^(1<<i))
        if z: return z

def component(a,b,allowed):
    seen = b
    while b:
        t = 0
        for i in bits(b): t |= a[i]
        b = t&allowed&~seen
        seen |= b
    return seen

def game(a,k,root=None,region=0):
    n=len(a)
    cl=[m|(1<<i) for i,m in enumerate(a)]
    c=np.array(cl,dtype=np.uint32)
    nbr=[list(bits(m)) for m in cl]
    lut=np.zeros((4,256),dtype=np.uint32)
    for j in range(4):
        for m in range(1,256):
            lo=m&-m; i=8*j+lo.bit_length()-1
            lut[j,m]=int(lut[j,m^lo])|(cl[i] if i<n else 0)
    W=np.full((n,)*k,(1<<n)-1,dtype=np.uint32)
    for j in range(k):
        dims=[1]*k; dims[j]=n; W &= ~c.reshape(dims)
    hist=[]
    ix=tuple(np.array(z) for z in zip(*combinations_with_replacement(range(n),k)))
    while True:
        rows=W[ix]
        hist.append((int(np.count_nonzero(rows)),sum(int(z).bit_count() for z in rows),
                     int(W[root])&region if root else 0))
        if not hist[-1][0]: return hist
        pre=lut[0,W&255]|lut[1,(W>>8)&255]|lut[2,(W>>16)&255]|lut[3,W>>24]
        for ax in range(k):
            t=np.moveaxis(pre,ax,0)
            pre=np.moveaxis(np.stack([np.bitwise_and.reduce(t[js],axis=0) for js in nbr]),0,ax)
        Z=W&pre
        if np.array_equal(Z,W): return hist
        W=Z

# Every remaining gateway may use either of the two indicated masks or
# any hard star. For each unordered pair allow all five unspecified edges
# among the four gateways, even when two masks are equal.
dc=[0]*29
for i,j in combinations(range(24),2):
    if set(E[i//2]).isdisjoint(E[j//2]): edge(dc,i,j)
for i in range(25,29): edge(dc,24,i)
star=[sum(3<<(2*i) for i,e in enumerate(E) if j in e) for j in range(6)]
cross=[(25,27),(25,28),(26,27),(26,28),(27,28)]
for xy,X,Y in [(0,16777024,16773360),(1,16776960,13434832)]:
    choices=sorted({X,Y,*star})
    assert ((X&~Y).bit_count(),(Y&~X).bit_count())==(4,3)
    counts=Counter(); samples={}
    for Z,T in combinations_with_replacement(choices,2):
        a0=dc.copy()
        for g,m in enumerate((X,Y,Z,T),25):
            for i in bits(m): edge(a0,i,g)
        if xy: edge(a0,25,26)
        free=((1<<24)-1)&~X; rem=free; D=0
        while rem:
            h=component(a0,rem&-rem,free); rem^=h
            if h&Y: D|=h
        for flags in range(32):
            a=a0.copy()
            for j in bits(flags): edge(a,*cross[j])
            counts["tested"]+=1
            if path(a,6): continue
            counts["P6-free"]+=1
            counts["contains hard gateway"]+=int(Z in star or T in star)
            W=game(a,3,(24,25,25),D)
            counts["W3 nonempty"]+=bool(W[-1][0])
            counts["touched survives one"]+=bool(W[min(1,len(W)-1)][2])
            counts["root touched initially"]+=bool(W[0][2])
            samples.setdefault(bool(Z in star or T in star),(Z,T,flags,W))
    print("29 vertices xy",xy,"counts",dict(counts),"examples (Z,T,flags,W3 tuples)",samples,flush=True)

# Deliberately put a neutral robber r behind a neutral connector z. No
# cop at v,x,x can reach z in one move; r therefore has the pass reply
# against every release. Require r's actual H-Mx component to meet Y.
# Vary the connector's core mask, its two side incidences, and the cross
# edges, testing full games only on actual connected P6-free completions.
v,x,y,z,r=12,13,14,22,23
X,Y=range(15,19),range(19,22)
H=((1<<24)-1) ^ (7<<12)
core=[0]*24
for i,j in combinations(range(12),2):
    if set(E[i]).isdisjoint(E[j]): edge(core,i,j)
edge(core,v,x); edge(core,v,y); edge(core,z,r)
for i in range(4):
    edge(core,i,x); edge(core,i,y)
for i in X: edge(core,x,i)
for i in Y: edge(core,y,i)
sidegraphs=[[],[(15,19),(16,20),(17,21),(18,19)],list(product(X,Y)),
            [(i,j) for i,j in product(X,Y) if (i-15)%3!=j-19]]
zchoices=sorted({15,4095,4095^15,4095^1,4095^16,
                 *(sum(1<<i for i,f in enumerate(E) if set(f).isdisjoint(e)) for e in E)})
for xy in (0,1):
    counts=Counter(); hists=Counter(); examples={}
    for mx,my,sideid in product((15,4095),(15,4095),range(len(sidegraphs))):
        b=core.copy()
        if xy: edge(b,x,y)
        for side,mask in ((X,mx),(Y,my)):
            for i in side:
                for j in bits(mask): edge(b,i,j)
        for i,j in sidegraphs[sideid]: edge(b,i,j)
        for mz,flags in product(zchoices,range(4)):
            counts["tested"]+=1
            a=b.copy()
            for j in bits(mz): edge(a,z,j)
            for k,side in enumerate((X,Y)):
                if flags>>k&1:
                    for j in side: edge(a,z,j)
            if component(a,1,H)!=H: continue
            D=component(a,1<<r,H&~a[x])
            if not D&a[y]: continue
            counts["r touched"]+=1
            if path(a,6): continue
            counts["P6-free and r touched"]+=1
            W=game(a,3,(v,x,x),D)
            assert W[1][2]&(1<<r)
            W2=game(a,2)
            c3=(W2[-1][0]==300 and W[-1][0]==0)
            death=next((i for i,t in enumerate(W) if not t[2]&(1<<r)),None)
            hists[c3,death]+=1
            examples.setdefault(c3,((mx,my,sideid,mz,flags),list(bits(D)),path(a,5),W2,W))
    print("24 vertices xy",xy,"counts",dict(counts),
          "(exactly 3 cops, r deletion round):",dict(hists),
          "examples ((mx,my,cross,mz,flags), touched component, P5, W2, W3):",examples,flush=True)
```
