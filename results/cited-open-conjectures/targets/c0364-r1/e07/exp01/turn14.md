```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
import hashlib, time
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
V=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:i for i,p in enumerate(V)}
edges=defaultdict(list)
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges[tuple(sorted((ix[p],ix[q])))].append(ix[t])
for i,j in V:
    if i+j<8: tri((i,j),(i+1,j),(i,j+1))
    if i+j<7: tri((i+1,j),(i,j+1),(i+1,j+1))
rh=[(*e,*t) for e,t in sorted(edges.items()) if len(t)==2]
R=np.zeros((84,45),dtype=np.int16)
for s,(a,b,c,d) in enumerate(rh): R[s,[a,b,c,d]]=[1,1,-1,-1]
paths=[[ix[i,0] for i in range(9)],[ix[8-i,i] for i in range(9)],[ix[0,8-i] for i in range(9)]]
D=np.zeros((3,8,45),dtype=np.int16)
for t,path in enumerate(paths):
    for i,(p,q) in enumerate(zip(path,path[1:])): D[t,i,[p,q]]=[-1,1]
bits=[[i for i in range(8) if m>>i&1] for m in range(256)]
rev=[int(f"{m:08b}"[::-1],2) for m in range(256)]
part=[tuple(reversed([p-t for t,p in enumerate(b)])) for b in bits]
@lru_cache(None)
def lr(a,b,c):
    if any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    tab={}; u=[0]*len(b)
    def go(t):
        if t==len(cells): return 1
        i,j=cells[t]; total=0
        for v in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if u[v]==b[v] or (v and u[v]>=u[v-1]): continue
            u[v]+=1; tab[i,j]=v
            total+=go(t+1)
            u[v]-=1; del tab[i,j]; 
            if total>=2: return 2
        return total
    return go(0)
F=[]
for r in range(1,8):
    ms=[m for m,b in enumerate(bits) if len(b)==r]
    groups=defaultdict(list)
    for m in ms: groups[sum(part[m])].append(m)
    for i in ms:
        for j in ms:
            if j<i: continue
            for k in groups[sum(part[i])+sum(part[j])]:
                if lr(part[i],part[j],part[k])==1:
                    F.append((i,j,rev[k]))
                    if i!=j: F.append((j,i,rev[k]))
F.sort()
assert len(F)==8499
H1=[[D[s,b].sum(axis=0) for b in bits] for s in range(3)]
H=np.array([sum(H1[s][m] for s,m in enumerate(f)) for f in F],dtype=np.int16)
ranks=np.array([f[0].bit_count() for f in F])
# Earlier exclusions are used only as these boundary lower bounds.
margin=np.where((ranks>=2)&(ranks<=6),2,1)
reps=[tuple(bytes.fromhex(t)) for t in
      "010180 010240 010420 010810 020220 020410 020808 040408".split()]
puzzles={}
for f in reps:
    h=H[F.index(f)]
    x=linprog(np.arange(84)%13,A_eq=R.T,b_eq=h,bounds=(0,1),method="highs").x
    S=np.flatnonzero(x>.5)
    assert len(S)==7 and np.array_equal(R[S].sum(axis=0),h)
    puzzles[f]=S

# Integral fundamental hives; their counterclockwise boundary gaps are
# binary. If a target has the required gaps, subtracting a seed is
# dominant. Horn and saturation guarantee an integer remainder whenever
# its Horn slacks are nonnegative. Independent seeds for distinct defect
# locations need NOT leave the same boundary remainder.
x,y=np.array(V).T
heights={}
def store(h):
    sl=R@h
    assert min(sl)>=0
    if not any(sl): return
    diff=D@h
    g=diff[:,:-1]-diff[:,1:]
    assert np.all((g==0)|(g==1))
    req=tuple(sum(1<<int(i) for i in np.flatnonzero(a)) for a in g)
    key=(req,tuple(sl))
    heights[key]=h.astype(np.int16)
for p in range(9):
    for v in (x,y,x+y): store(np.minimum(0,v-p))
for a,b in V:
    for sig in (-1,1): store(np.minimum(np.minimum(0,sig*(x-a)),sig*(b-y)))
keys=sorted(heights)
Q=np.array([heights[key] for key in keys])
need=(H@Q.T).T
assert np.min(need)>=0
print("Elementary hives:",len(Q),"Horn-max profiles (Weyl, middle, anti-Weyl):",
      dict(Counter((int(v[ranks==1].max()),int(v[(ranks>1)&(ranks<7)].max()),
                    int(v[ranks==7].max())) for v in need)),flush=True)

# Strengthen the margin for each individual support without assuming
# anything about gap magnitudes. Within a fixed rank use differences of
# Horn normals: any universally stronger slack at positive gaps inherits
# the weaker facet's margin plus the integral gap differences. For
# efficiency, it suffices to find ONE such weaker facet per seed and bad
# inequality. Use only unit exchanges on two sides (and their multiples).
# Normal differences on equal-rank subsets have zero side sums, so each
# difference has integer coefficients in the 21 gap variables with no
# determinant shifts or trace congruence.
def bcode(a): return sum(1<<int(i) for i in np.flatnonzero(a))
ind=np.array([[[int(m>>i&1) for i in range(8)] for m in f] for f in F],dtype=np.int8)
coeff=ind.cumsum(axis=2)[:,:,:7].reshape(-1,21).astype(np.int8)
fi={f:i for i,f in enumerate(F)}
@lru_cache(None)
def exchanges(i):
    f=F[i]; r=ranks[i]; out=[]
    for s,t in combinations(range(3),2):
        for a in bits[f[s]]:
            for b in bits[f[t]]:
                for d in range(-7,8):
                    if not d or not (0<=a+d<8 and 0<=b-d<8): continue
                    if f[s]>>(a+d)&1 or f[t]>>(b-d)&1: continue
                    g=list(f); g[s]^=(1<<a)|(1<<(a+d)); g[t]^=(1<<b)|(1<<(b-d))
                    j=fi.get(tuple(g))
                    if j is None: continue
                    v=coeff[i]-coeff[j]
                    assert ranks[j]==r and np.max(np.abs(v))==1
                    out.append((bcode(v<0),bcode(v>0)))
    return tuple(sorted(set(out)))
costs=np.array([sum(not(m&((1<<j)-(1<<i))) for i,j in combinations(range(8),2))
                for m in range(128)])
valid=np.flatnonzero(costs<=9)
L,M,N=np.meshgrid(valid,valid,valid,indexing="ij")
ok=(costs[L]+costs[M]+costs[N]<=13)
masks=(L[ok]+(M[ok]<<7)+(N[ok]<<14)).astype(np.int32)
del L,M,N
assert len(masks)==638871
def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
allm=(1<<len(masks))-1
support=[pack((masks>>i)&1) for i in range(21)]
@lru_cache(None)
def absent(v):
    w=allm
    while v:
        t=v&-v; w &= ~support[t.bit_length()-1]; v-=t
    return w
@lru_cache(None)
def atleast(v,k):
    if k<=0: return allm
    if k>v.bit_count(): return 0
    b=v&-v
    return (atleast(v-b,k-1)&support[b.bit_length()-1])|atleast(v-b,k)
@lru_cache(None)
def improved(i,k):
    if k<=0: return allm
    z=0
    for neg,pos in exchanges(i):
        if pos.bit_count()>=k: z |= absent(neg)&atleast(pos,k)
    return z
def compatible(req):
    z=allm
    for u,a in enumerate(req):
        for i in range(7):
            if a>>i&1: z &= support[7*u+i]
    return z
def idxs(z):
    while z:
        b=z&-z; yield b.bit_length()-1; z-=b
good=[]
for a,(req,sl) in enumerate(keys):
    w=compatible(req)
    for i in np.flatnonzero(need[a]>margin):
        w &= improved(int(i),int(need[a,i]-margin[i]))
        if not w: break
    good.append(w)
print("Safe elementary seed domains: nonempty",sum(bool(w) for w in good),
      "largest",max(w.bit_count() for w in good),"seconds",round(time.monotonic()-start,1),flush=True)

# On-wall sums of elementary hives at the SAME boundary can be substituted
# for one another. Enumerate 2- and 3-summand decompositions of binary-gap
# boundaries and use up to four explicitly distinct integer hives. This
# also certifies multiple hives INSIDE a single defect class. It is not
# enough to count decompositions: their rhombus vectors must differ.
from itertools import combinations_with_replacement
reqvec=[a|(b<<7)|(c<<14) for (a,b,c),_ in keys]
slvec=np.array([sl for _,sl in keys],dtype=np.int8)
groups=defaultdict(set)
for k in (1,2,3):
    for T in combinations(range(len(keys)),k):
        constraint=0
        for i in T:
            if constraint&reqvec[i]: break
            constraint|=reqvec[i]
        else:
            # At fixed gaps the slopes' determinant shifts are immaterial.
            # Normalize later by affine functions before summing hives.
            groups[constraint].add(slvec[list(T)].sum(axis=0,dtype=np.int8).tobytes())
multi=sorted(((g,v) for g,v in groups.items() if len(v)>=2),
             key=lambda t:(-min(len(t[1]),4),t[0].bit_count(),t[0]))
print("Binary boundaries with >=2 distinct displayed hives:",len(multi),flush=True)
# Map a binary gap profile directly to 8 times each Horn slack. Trace
# determines the missing side constants; no numerical feasibility is used.
weights=np.tile(np.arange(1,8),3)
norm=8*coeff.astype(np.int16)-ranks[:,None]*weights
assert all(np.array_equal(8*v,norm[:,list(idxs(g))].sum(axis=1)) for g,v in zip(reqvec,need))

levels={f:[[0]*5 for _ in range(7)] for f in reps}
def include(f,by,domain):
    # by is a lower bound for the number of different hives in each
    # defect class. At a fixed class take a max over seeds, NEVER a sum.
    for j,k in enumerate(by):
        for h in range(1,min(4,k)+1): levels[f][j][h] |= domain
for j,w in enumerate(good):
    if not w: continue
    for f,S in puzzles.items():
        v=slvec[j,S]
        if v.sum()==1: include(f,v,w)

def thresholds(f):
    A=[allm,0,0,0,0]
    for lev in levels[f]:
        prev=A[:]
        for k in range(1,5):
            for h in range(1,k+1): A[k] |= prev[k-h]&lev[h]
    return A
before={f:thresholds(f)[4].bit_count() for f in reps}
tested=certified=0; proof=hashlib.sha256()
for g,ss in multi:
    if time.monotonic()-start>252: break
    samples=np.array([np.frombuffer(v,dtype=np.int8) for v in sorted(ss)])
    relevant={}
    for f,S in puzzles.items():
        a=samples[:,S]
        if a[0].sum()!=1: continue
        assert np.all(a.sum(axis=1)==1)
        relevant[f]=a.sum(axis=0).tolist()
    if not relevant: continue
    tested+=1
    val=norm[:,list(idxs(g))].sum(axis=1)
    assert not np.any(val%8) and val.min()>=0
    val//=8
    w=compatible((g&127,(g>>7)&127,g>>14))
    for i in sorted(np.flatnonzero(val>margin),key=lambda j:-int(val[j]-margin[j])):
        w &= improved(int(i),int(val[i]-margin[i]))
        if not w: break
    if not w: continue
    certified+=1
    for f,by in relevant.items(): include(f,by,w)
    proof.update(g.to_bytes(3,"little")); proof.update(w.to_bytes((len(masks)+7)//8,"little"))
print("Multiple-hive seeds tested / with certified domain:",tested,certified,flush=True)
for f in reps:
    lev=thresholds(f)
    # Masks below are counterclockwise: third-side bit 6 is the first
    # physical nu gap. For f=010180 isolate the double leading flat case.
    dom=allm if f!=(1,1,128) else absent(1|(1<<7))
    print(bytes(f).hex(),"elementary four-class supports (all)",before[f],
          "domain",dom.bit_count(),"truncated threshold histogram",
          [(lev[k]&dom&~(lev[k+1] if k<4 else 0)).bit_count() for k in range(5)])
print("Positive projection replay SHA256:",proof.hexdigest(),"seconds",round(time.monotonic()-start,1))
```
