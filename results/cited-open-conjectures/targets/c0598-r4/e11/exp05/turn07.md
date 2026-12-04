```python
import itertools as I
import math
import random
from collections import Counter
import numpy as np

def bit(j): return 1 << j
def ids(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def mask(js): return sum(bit(j) for j in js)
def norm(v):
    a = next(x for x in v if x)
    return tuple(a*x % 3 for x in v)
P = sorted({norm(v) for v in I.product(range(3), repeat=6)
            if 1 <= sum(x != 0 for x in v) <= 3})
n = len(P); ALL = (1<<n)-1
def sym(p,q):
    return sum(p[i]*q[i+1]-p[i+1]*q[i] for i in (0,2,4)) % 3
A = [mask(j for j,q in enumerate(P) if sym(p,q)) for p in P]
v,x,y = map(P.index, [(0,0,0,0,1,0),(0,0,0,0,0,1),(1,0,0,0,0,1)])
core = ALL & ~(A[v]|bit(v))
X,Y = core&A[x]&~A[y], core&A[y]&~A[x]
Z = core&~(A[x]|A[y])
xs,ys = list(ids(X)),list(ids(Y))
assert (n,len(xs),len(ys),Z.bit_count()) == (116,7,19,13)

def residuals(S,U,lim):
    def dfs(first,last,extra,room,avail,k):
        cand = A[last]&avail
        if not room: cand &= S
        if k == 5:
            for j in ids(cand & ~((1<<(first+1))-1)):
                yield extra | (bit(j)&~S)
            return
        later = avail&~A[last]
        for j in ids(cand):
            b=bit(j)
            yield from dfs(first,j,extra|(b&~S),room-int(not (b&S)),later&~b,k+1)
    for p in ids(U):
        b=bit(p); outside=int(not (b&S))
        if outside<=lim: yield from dfs(p,p,b&~S,lim-outside,U^b,1)

def component(p,U):
    seen=todo=bit(p)
    while todo:
        ne=0
        for j in ids(todo): ne |= A[j]
        todo=ne&U&~seen; seen |= todo
    return seen

rng=random.Random(20261206)
shapes=[(5,2),(4,3),(2,5),(3,4)]
data={}; census={s:Counter() for s in shapes}; sample={s:[] for s in shapes}
for i,j in shapes:
    xp=[(mask(a),mask(xs[k] for k in a)) for a in I.combinations(range(len(xs)),i)]
    yp=[(mask(a),mask(ys[k] for k in a)) for a in I.combinations(range(len(ys)),j)]
    allcols=(1<<len(yp))-1
    singles=[0]*len(ys)
    for col,(h,_) in enumerate(yp):
        for k in ids(h): singles[k] |= bit(col)
    data[i,j]=(xp,yp,allcols,singles,{0:allcols})
xid={p:i for i,p in enumerate(xs)}; yid={p:i for i,p in enumerate(ys)}
for r in ids(Z):
    B=mask((v,x,y,r))
    obs={(mask(xid[p] for p in ids(f&X)),mask(yid[p] for p in ids(f&Y)))
         for f in residuals(B,B|X|Y,6)}
    assert (0,0) not in obs
    for shape in shapes:
        i,j=shape; xp,yp,allcols,singles,cache=data[shape]
        bad=[0]*(1<<len(xs))
        for a,b in obs:
            if a.bit_count()>i or b.bit_count()>j: continue
            if b not in cache:
                m=allcols
                for l in ids(b): m &= singles[l]
                cache[b]=m
            bad[a] |= cache[b]
        for k in range(len(xs)):
            for a in range(len(bad)):
                if a&bit(k): bad[a] |= bad[a^bit(k)]
        touchY=0
        for p in ids(Y&A[r]): touchY |= singles[yid[p]]
        c=census[shape]
        for a,xx in xp:
            c['all']+=len(yp)
            good=allcols^bad[a]
            c['free']+=good.bit_count()
            if not xx&A[r]: continue
            good &= touchY
            c['touch']+=good.bit_count()
            for col in ids(good):
                H=bit(r)|xx|yp[col][1]
                if component(r,H)!=H: continue
                c['connected']+=1
                record=(r,B|H)
                if len(sample[shape])<8: sample[shape].append(record)
                else:
                    l=rng.randrange(c['connected'])
                    if l<8: sample[shape][l]=record
for s in shapes:
    c=census[s]
    print("ternary X,Y split",s,"all / P6-free / both touch r / connected root core:",
          [c[k] for k in ('all','free','touch','connected')],flush=True)

def game(S,D,edges,root,k):
    ps=list(ids(D)); cs=list(ids(S)); m=len(ps); size=len(cs)
    ix={p:j for j,p in enumerate(ps)}
    cl=[mask(ix[q] for q in ids((edges[p]|bit(p))&D)) for p in ps]
    moves=[[j for j,q in enumerate(cs) if q==p or A[p]&bit(q)] for p in cs]
    nc=(m+63)//64; low=(1<<64)-1
    safe=[((1<<m)-1)^cl[ix[p]] for p in cs]
    sf=np.array([[(t>>(64*l))&low for l in range(nc)] for t in safe],dtype=np.uint64)
    w=np.full((size,)*k+(nc,),np.uint64(low))
    for axis in range(k):
        sh=[1]*k+[nc]; sh[axis]=size
        w &= sf.reshape(sh)
    rows=tuple(np.array(j) for j in zip(*I.combinations_with_replacement(range(size),k)))
    rt=tuple(cs.index(p) for p in root[:k]); ri=ix[root[-1]]
    lut=np.zeros(((m+7)//8,256,nc),dtype=np.uint64)
    for j,l in enumerate(lut):
        for u in range(1,256):
            b=u&-u; a=8*j+b.bit_length()-1
            t=cl[a] if a<m else 0
            l[u]=l[u-b]|np.array([(t>>(64*h))&low for h in range(nc)],np.uint64)
    hist=[]
    while True:
        t=w[rows]
        hist.append((int(np.count_nonzero(np.any(t!=0,axis=-1))),
                     sum(int(h).bit_count() for h in t.flat),
                     (int(w[rt+(ri//64,)])>>(ri%64))&1))
        if not hist[-1][0]: break
        d=np.zeros_like(w)
        for j,l in enumerate(lut):
            d |= l[((w[...,j//8]>>(8*(j%8)))&255).astype(np.uint8)]
        for axis in range(k):
            a=np.moveaxis(d,axis,0); o=np.empty_like(a)
            for i,nb in enumerate(moves): o[i]=np.bitwise_and.reduce(a[nb],axis=0)
            d=np.moveaxis(o,0,axis)
        new=w&d
        if np.array_equal(new,w): break
        w=new
    return hist

def haspath(G):
    def dfs(p,avail,k):
        cand=avail&A[p]
        if k==5: return bool(cand)
        later=avail&~A[p]
        return any(dfs(q,later&~bit(q),k+1) for q in ids(cand))
    return any(dfs(p,G^bit(p),1) for p in ids(G))

def extend(S,D,r,target):
    G=S
    add=list(ids(D&core&~(X|Y|S))); rng.shuffle(add)
    for p in add:
        if A[p]&G&core and not haspath(G|bit(p)): G|=bit(p)
        if (G&core).bit_count()>=12: break
    add=list(ids(D&~(X|Y|G))); rng.shuffle(add)
    for p in add:
        if A[p]&G and not haspath(G|bit(p)): G|=bit(p)
        if G.bit_count()>=target: break
    assert component(r,G)==G and G&(X|Y)==S&(X|Y)
    assert not haspath(G)
    return G

for shape in shapes:
    rel=Counter(); exact=Counter(); orders=Counter(); cores=Counter(); seen=set()
    for j,(r,S) in enumerate(sample[shape]):
        root=(v,x,y,r)
        assert not haspath(S)
        f1=set(residuals(S,ALL,1))
        assert all(f.bit_count()==1 for f in f1)
        D=ALL^sum(f1)
        h=game(S,D,A,root,3)
        if h[-1][0]:
            rel['pair refinements']+=1
            e=A.copy()
            for f in set(residuals(S,D,2)):
                a,b=ids(f)
                e[a]&=~bit(b); e[b]&=~bit(a)
            h=game(S,D,e,root,3)
        rel['tested']+=1
        rel['nonempty fixed rows']+=bool(h[-1][0])
        rel['no winning initial seed triple']+=(h[-1][0]==math.comb(S.bit_count()+2,3))
        rel['root survives']+=h[-1][2]
        rel['max deletions']=max(rel['max deletions'],len(h)-1)
        if h[-1][2]: print("RELAXED rooted survivor, lex point indices",list(ids(S)),root,h,flush=True)
        for target in (20,26,32):
            G=extend(S,D,r,target)
            if G.bit_count()<20:
                exact['short attempts']+=1; continue
            if G in seen: continue
            seen.add(G); orders[G.bit_count()]+=1
            H=component(r,G&core); cores[H.bit_count()]+=1
            assert H&(X|Y)==S&(X|Y)
            assert component(r,H&~A[x])&A[y]
            h3=game(G,G,A,root,3); h2=game(G,G,A,root,2)
            exact['tested']+=1
            exact['W2 all rows survive']+=h2[-1][0]==math.comb(G.bit_count()+1,2)
            exact['W3 nonempty fixed rows']+=bool(h3[-1][0])
            exact['W3 rooted survives']+=h3[-1][2]
            exact['W3 max deletions']=max(exact['W3 max deletions'],len(h3)-1)
            if h3[-1][0]:
                print("EXACT stable selection", [P[p] for p in ids(G)],root,h3,flush=True)
    print("split",shape,"seed-cop relaxations",dict(rel),"unrestricted",dict(exact),
          "order histogram",sorted(orders.items()),"actual H order histogram",sorted(cores.items()),flush=True)
```
