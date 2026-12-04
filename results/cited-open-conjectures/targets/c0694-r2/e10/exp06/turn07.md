```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import defaultdict, Counter
from hashlib import sha256
from time import monotonic
import numpy as np

start = monotonic()
rng = np.random.Generator(np.random.PCG64(160112))

def mul(x,y):
    z=0
    while y:
        if y&1: z^=x
        x=(x<<1)^(11 if x&4 else 0)
        y>>=1
    return z

def pw(x,e):
    y=1
    for _ in range(e): y=mul(y,x)
    return y

def mob(a,b,c,d,e):
    return tuple(mul(n,pw(h,6)) if h else 8 for n,h in
        [(mul(a,pw(x,e))^b,mul(c,pw(x,e))^d) for x in range(8)]+[(a,c)])

def parity(p):
    return sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2

L={mob(a,b,c,d,e) for a,b,c,d in product(range(8),repeat=4)
   if mul(a,d)!=mul(b,c) for e in (1,2,4)}
lab={}; rep=[[],[]]
for p in permutations(range(9)):
    if p not in lab:
        s=parity(p); j=len(rep[s]); rep[s].append(p)
        for l in L: lab[tuple(p[i] for i in l)]=j
assert [len(r) for r in rep]==[120,120]
I=tuple(range(16)); J=tuple(range(9))
K={(u,v,b):tuple((mul(u,i%8)^v)+8*((i//8)^b) for i in I)
   for u in range(1,8) for v in range(8) for b in range(2)}

@lru_cache(None)
def norm(P):
    x=P[0]%8; y=next(z%8 for z in P if z%8!=x)
    u=pw(x^y,6); h=K[u,mul(u,x),P[0]//8]
    return tuple(h[i] for i in P),h

@lru_cache(None)
def rest(P): return tuple(i for i in I if i not in P)

@lru_cache(None)
def sign(P): return parity(rest(P)+P)

@lru_cache(None)
def amap(q,s):
    return np.array([lab[tuple(q[x] for x in p)] for p in rep[s]],dtype=np.int32)

def invmap(q,s): return np.argsort(amap(q,s)).astype(np.int32)

core=sorted({norm(tuple(z for i in range(3) for z in (v[i]+8*b[i],v[i]+8*(1-b[i])))+
                  (v[3]+8*b[3],))[0]
             for v in permutations(range(8),4) for b in product(range(2),repeat=4)})
assert len(core)==240

# For each odd placement generate its rows on demand, retaining only an
# inverse map from the even phase at a neighbor to the odd phase it covers.
nbr=defaultdict(list)
inner={}
for i,P in enumerate(core):
    S=rest(P); arcs=[]
    for a,b in combinations(J,2):
        t=list(J); t[a],t[b]=t[b],t[a]
        arcs.append(amap(tuple(t),sign(P)))
    inner[P]=np.stack(arcs,axis=1)
    for j,a in enumerate(P):
        for b in P[j+1:]+S:
            t=tuple(b if x==a else a if x==b else x for x in I)
            Q,h=norm(tuple(t[x] for x in P)); R=rest(Q)
            q=tuple(R.index(h[t[x]]) for x in S)
            nbr[Q].append((i,invmap(q,1^sign(P))))
ix={P:i for i,P in enumerate(core)}
slices=[[i for i,P in enumerate(core) if P[4]%8==k] for k in range(2,8)]
assert all(len(a)==40 for a in slices)
N=28800
ph={}
foot=[]
for i,P in enumerate(core):
    A=np.column_stack([i*120+inner[P]]+[j*120+v for j,v in nbr[P]])
    assert A.shape==(120,48) and all(len(set(row))==48 for row in A)
    foot.append(A)

# Choose actual integral phases, not projected counts. The six subproblems
# for internal coverage are separate, but the exterior choices below are shared.
def choose_inside(ids,seconds):
    deadline=monotonic()+seconds
    best=10**9
    while monotonic()<deadline:
        occ=np.zeros(N,dtype=np.int16); choice={}
        for i in rng.permutation(ids):
            A=foot[i]; w=occ[A].sum(axis=1)
            c=int(rng.choice(np.flatnonzero(w==w.min())))
            choice[i]=c; occ[A[c]]+=1
        for step in range(600):
            bad=[i for i in ids if np.any(occ[foot[i][choice[i]]]>1)]
            if not bad:
                return {core[i]:int(c) for i,c in choice.items()}
            best=min(best,int(np.maximum(occ-1,0).sum()))
            i=int(rng.choice(bad)); A=foot[i]
            occ[A[choice[i]]]-=1
            w=occ[A].sum(axis=1); low=w.min()
            c=int(rng.choice(np.flatnonzero(w<=low+(rng.random()<0.035))))
            choice[i]=c; occ[A[c]]+=1
    print("inside timeout",len(ids),"best excess",best,flush=True)
    return None

# All slices are isomorphic by permuting the abscissae and preserving the
# vertical flip. Transport the first solution, correcting output parity by
# swapping two projective inputs only if needed (the abscissa permutation
# is used on both layers, so its permutation on all 16 points is even).
base=choose_inside(slices[0],13)
if base is None:
    subset=[i for i in slices[0] if core[i][2]//8==0 and core[i][4]//8==0]
    base=choose_inside(subset,8)
assert base is not None
for k in range(2,8):
    h=tuple(((k if i%8==2 else 2 if i%8==k else i%8)+8*(i//8)) for i in I)
    for P,c in base.items():
        Q=tuple(h[x] for x in P)
        assert Q==norm(Q)[0]
        S=rest(P); R=rest(Q); p=rep[sign(P)][c]
        d=lab[tuple(R.index(h[S[x]]) for x in p)]
        ph[Q]=d
occ=np.zeros(N,dtype=np.int16)
# For the fallback sub-slice, some of the rows hit are outside the chosen core.
for P,c in ph.items(): occ[foot[ix[P]][c]]+=1
assert all(occ[120*ix[P]:120*(ix[P]+1)].max()<=1 for P in ph)
print("internally packed placements",len(ph),"base phases in lex placement order",
      [base[P] for P in sorted(base)],flush=True)

# Choose one phase per two-ended exterior placement, requiring both covered
# rows to be free. Single-ended placements can fill their remaining rows
# by arbitrary bijection after the two-ended assignment is verified.
def fill(keys,seconds):
    ins=set(keys); ids={ix[P] for P in ins}; deadline=monotonic()+seconds
    occupied=np.zeros(N,dtype=np.int16)
    for P in keys:
        for j in foot[ix[P]][ph[P]]:
            if int(j)//120 in ids: occupied[j]+=1
    assert occupied.max()<=1
    singles=defaultdict(list); E=[]; aa=[]; bb=[]; dom=[]
    for Q in sorted(nbr):
        if Q in ins: continue
        ar=[(i,v+i*120) for i,v in nbr[Q] if i in ids]
        if not ar: continue
        if len(ar)==1:
            i,v=ar[0]; singles[i].append((Q,v)); continue
        if len(ar)!=2:
            print("skipping patch with exterior degree",len(ar),flush=True)
            return
        (_,v),(_,w)=ar
        D=np.flatnonzero((occupied[v]==0)&(occupied[w]==0))
        assert len(D)
        E.append(Q); aa.append(v); bb.append(w); dom.append(D)
    occ=occupied.copy(); ne=len(E); choice=np.zeros(ne,dtype=np.int32)
    def place(e,noise):
        D=dom[e]; a=aa[e][D]; b=bb[e][D]
        cost=occ[a]+occ[b]; lo=cost.min()
        j=int(rng.choice(np.flatnonzero(cost<=lo+noise)))
        choice[e]=D[j]; occ[a[j]]+=1; occ[b[j]]+=1
    for e in rng.permutation(ne): place(e,False)
    best=int(np.maximum(occ-1,0).sum()); steps=0
    while occ.max()>1 and monotonic()<deadline:
        bad=[e for e,c in enumerate(choice) if occ[aa[e][c]]>1 or occ[bb[e][c]]>1]
        for e in rng.permutation(bad):
            c=choice[e]; a,b=aa[e][c],bb[e][c]
            if occ[a]==occ[b]==1: continue
            occ[a]-=1;occ[b]-=1
            place(e,rng.random()<0.025); steps+=1
        best=min(best,int(np.maximum(occ-1,0).sum()))
    print("patch",len(keys),"two-ended",ne,"single-ended",sum(map(len,singles.values())),
          "best excess",best,"repair moves",steps,flush=True)
    if occ.max()>1: return
    chosen={P:ph[P] for P in keys}
    chosen.update((Q,int(c)) for Q,c in zip(E,choice))
    for i in ids:
        free=np.flatnonzero(occ[120*i:120*i+120]==0)
        assert len(free)==len(singles[i])
        for r,(Q,v) in zip(free,singles[i]):
            c=int(np.flatnonzero(v==i*120+r)[0])
            chosen[Q]=c; occ[v[c]]+=1
    assert all(np.all(occ[120*i:120*i+120]==1) for i in ids)

    # Independent verifier in the paper's multiplication convention: for
    # every selected representative e, left multiplication by (a b) swaps
    # entries a,b of its image tuple. Count multiplicities after L,K reduction.
    verify=np.zeros((len(core),120),dtype=np.int16)
    for Q,c in chosen.items():
        R=rest(Q); g=[R[x] for x in rep[sign(Q)][c]]+list(Q)
        for a,b in combinations(I,2):
            g[a],g[b]=g[b],g[a]
            P,h=norm(tuple(g[9:]))
            if P in ins:
                S=rest(P); d=lab[tuple(S.index(h[x]) for x in g[:9])]
                verify[ix[P],d]+=1
            g[a],g[b]=g[b],g[a]
    hist=Counter(int(x) for i in ids for x in verify[i])
    assert hist=={1:120*len(keys)}
    dig=sha256(b''.join(bytes(P)+bytes([c]) for P,c in sorted(chosen.items()))).hexdigest()
    print("VERIFIED",len(keys),"placements;",len(chosen),"incident columns; odd-row histogram",
          dict(hist),"SHA256",dig,flush=True)

for k,sec in [(1,4),(3,12),(5,30),(6,60)]:
    if monotonic()-start>215: break
    keys=sorted(P for P in ph if P[4]%8<2+k)
    fill(keys,sec)
```
