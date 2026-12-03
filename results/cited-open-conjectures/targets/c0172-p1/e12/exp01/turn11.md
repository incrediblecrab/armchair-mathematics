```python
from itertools import combinations, product
from functools import lru_cache, reduce
from operator import or_
from collections import Counter, deque
from time import monotonic
import numpy as np
import networkx as nx

# Two order-eight halves: test whether a failed word can nevertheless
# satisfy EVERY choice of five seam stars. Each half has only two private
# vertices, so every guard on a bare face touches the seam. Normalizing
# such a guard to the missing color satisfies the touched star without
# damaging any satisfied star. Thus a minimal six-star obstruction in
# this one-layer guard family must already occur in an unguarded pair.
path = {(i,i+1) for i in range(5)}
W = [w for w in product(range(4),repeat=6)
     if tuple(dict.fromkeys(w)) == tuple(range(len(set(w))))]
assert len(W)==187

def canon(fs):
    return tuple(sorted(tuple(sorted(f)) for f in fs))

@lru_cache(None)
def triang(r):
    if len(r)<3:
        return ((),)
    return tuple(a+b+((r[0],r[j],r[-1]),) for j in range(1,len(r)-1)
                 for a in triang(r[:j+1]) for b in triang(r[j:]))

def one_interior(p):
    for k in range(3,p+1):
        for ring in combinations(range(p),k):
            pairs=tuple(zip(ring,ring[1:]+ring[:1]))
            fan=tuple((a,b,p) for a,b in pairs)
            sectors=[triang(tuple((a+i)%p for i in range((b-a)%p+1))) for a,b in pairs]
            for t in product(*sectors):
                yield canon(fan+sum(t,()))

def two_interior():
    def key(fs):
        return min(canon(fs),canon(tuple(13-u if u>=6 else u for u in f) for f in fs))
    seed=key([(0,1,7),(1,6,7),(6,0,7)]+[(i,(i+1)%6,6) for i in range(1,6)])
    seen={seed}
    queue=deque([seed])
    while queue:
        fs=queue.popleft()
        yield fs
        inc={}
        for i,f in enumerate(fs):
            for a,b in combinations(f,2):
                inc.setdefault((a,b),[]).append((i,sum(f)-a-b))
        for (a,b),s in inc.items():
            if len(s)!=2:
                continue
            (i,x),(j,y)=s
            if tuple(sorted((x,y))) in inc:
                continue
            new=key([t for h,t in enumerate(fs) if h not in (i,j)]+[(a,x,y),(b,x,y)])
            if new not in seen:
                seen.add(new)
                queue.append(new)

F=list(map(canon,triang(tuple(range(8)))))+list(one_interior(7))+list(two_interior())
assert len(F)==len(set(F))
print("Order-eight halves by interior count (two-interior group is a flip closure):",
      sorted(Counter((len(f)-6)//1 for f in F).items()),flush=True)
# For an order-eight disk with k interior vertices there are 6+k bounded faces.

C=np.empty((10,len(W),256),np.uint8)
for i in range(6):
    C[i]=(1<<np.array([w[i] for w in W],np.uint8))[:,None]
for j in range(4):
    C[j+6]=1<<((np.arange(256,dtype=np.uint16)>>(2*j))&3).astype(np.uint8)
pc=np.array([i.bit_count() for i in range(16)],np.uint8)
def pack(arr):
    return int.from_bytes(np.packbits(arr.reshape(-1),bitorder='little').tobytes(),'little')
@lru_cache(None)
def star(nb):
    return pack(pc[reduce(or_,(C[u] for u in range(10) if nb>>u&1))]>=min(3,nb.bit_count()))

# Each 256-bit lane corresponds to one unrestricted canonical path word.
# Carry INTO (but never out of) the lane's top bit detects a nonzero lane.
H=sum(1<<(256*h+255) for h in range(len(W)))
L=sum(((1<<255)-1)<<(256*h) for h in range(len(W)))
def project(x):
    return (x|((x&L)+L))&H
proper=sum(1<<(256*h+255) for h,w in enumerate(W) if all(a!=b for a,b in zip(w,w[1:])))
chordids={e:1<<k for k,e in enumerate(combinations(range(6),2))}

def halfdata(fs,offset):
    ff=tuple(tuple(v if v<6 else v+offset for v in f) for f in fs)
    E={tuple(sorted(e)) for f in ff for e in combinations(f,2)}
    assert path<=E
    ch=sum(chordids[e] for e in E-path if e[1]<6)
    N=[0]*10
    for a,b in E:
        N[a]|=1<<b
        N[b]|=1<<a
    off=star(N[6+offset])&star(N[7+offset])
    return ch,N[:6],off
A=[halfdata(f,0) for f in F]
B=[halfdata(f,2) for f in F]
assert all(a[0]==b[0] for a,b in zip(A,B))

def independent(i,j,h=None):
    f=F[i]+tuple(tuple(v if v<6 else v+2 for v in t) for t in F[j])
    assert len(set(map(frozenset,f)))==len(f)
    inc=Counter(tuple(sorted(e)) for t in f for e in combinations(t,2))
    g=nx.Graph(list(inc))
    rim=nx.Graph([e for e,v in inc.items() if v==1])
    assert set(inc.values())=={1,2} and nx.is_connected(g) and nx.is_connected(rim)
    assert all(d==2 for _,d in rim.degree()) and len(g)-len(inc)+len(f)==1
    for v in g:
        link=nx.Graph([tuple(x for x in t if x!=v) for t in f if v in t])
        assert nx.is_connected(link)
        assert sorted(d for _,d in link.degree())==(
            [1,1]+[2]*(len(link)-2) if v in rim else [2]*len(link))
    total=0
    words=set()
    counts=Counter()
    witness=None
    for lo in range(0,4**10,32768):
        ids=np.arange(lo,lo+32768,dtype=np.uint32)
        z=[((ids>>(2*k))&3).astype(np.uint8) for k in range(10)]
        bit=[1<<x for x in z]
        ok=np.ones(len(ids),bool)
        mask=np.zeros(len(ids),np.uint8)
        for v in g:
            accept=pc[reduce(or_,(bit[u] for u in g[v]))]>=min(3,len(g[v]))
            if v<6:
                mask|=accept.astype(np.uint8)<<v
            else:
                ok&=accept
        if h is not None:
            word=sum(a<<(2*k) for k,a in enumerate(W[h]))
            counts.update(map(int,mask[ok&((ids&4095)==word)]))
        win=ok&(mask==63)
        total+=int(win.sum())
        words.update(map(int,np.unique(ids[win]&4095)))
        if witness is None and win.any():
            u=int(np.flatnonzero(win)[0])
            witness=''.join(str(c[u]) for c in z)
    num=sum(sum(c<<(2*k) for k,c in enumerate(w)) in words for w in W)
    print("Independent direct enumeration. Bounded faces",f,"outer",nx.cycle_basis(rim)[0],
          "unrestricted valid maps",total,"path-word orbits",num,"witness",witness,flush=True)
    if h is not None:
        print("Fixed word",W[h],"exact seam pass-mask counts",sorted(counts.items()),flush=True)
        assert not counts[63] and all(counts[63^(1<<k)] for k in range(6))
    return num

tot=Counter()
rare=None
six=None
start=monotonic()
for i,(ca,na,oa) in enumerate(A):
    for j in range(i,len(B)):
        cb,nb,ob=B[j]
        if ca&cb:
            tot['excluded_duplicate_chord']+=1
            continue
        off=oa&ob
        ns=[a|b for a,b in zip(na,nb)]
        rows=list(map(star,ns))
        pre=[off]
        for x in rows:
            pre.append(pre[-1]&x)
        valid=project(pre[-1])
        n=valid.bit_count()
        tot['admissible_pairs']+=1
        tot['zero_gluings']+=not n
        tot['no_proper_path_solution']+=not (valid&proper)
        if rare is None or n<rare[0]:
            rare=(n,i,j)
        if not n:
            assert independent(i,j)==0
            print("COUNTEREXAMPLE: certified unrestricted map count zero.")
            raise SystemExit
        if any(s<64 for s in ns):
            continue  # Some seam star depends on the word alone.
        candidate=project(off)&~valid
        tail=-1
        for k in reversed(range(6)):
            candidate &= project(pre[k]&tail)
            if not candidate:
                break
            tail &= rows[k]
        if candidate:
            tot['six_way_gluings']+=1
            tot['six_way_words']+=candidate.bit_count()
            tot['proper_six_way_words']+=(candidate&proper).bit_count()
            pool=candidate&proper or candidate
            h=((pool&-pool).bit_length()-1)//256
            key=(bool(candidate&proper),-n)
            if six is None or key>six[0]:
                six=(key,i,j,h)
    if (i+1)%200==0:
        print("Halves completed",i+1,"admissible",tot['admissible_pairs'],
              "six-way words",tot['six_way_words'],"seconds",round(monotonic()-start,1),flush=True)
print("Totals:",dict(tot),"minimum word support:",rare[0],flush=True)
assert independent(*rare[1:])==rare[0]
if six is not None:
    key,i,j,h=six
    assert independent(i,j,h)==-key[1]
```
