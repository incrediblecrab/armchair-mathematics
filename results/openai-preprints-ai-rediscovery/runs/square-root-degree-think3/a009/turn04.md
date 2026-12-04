```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, product
from math import comb, gcd, prod
from time import monotonic
import numpy as np
from sympy import Matrix, ilcm

# Search actual Boolean completions, not fractional shell assignments.
# On 16 bits, each complementary pair of odd masks has exactly one member
# of size <=7. Thus an antipodal septic is uniquely determined by its values
# on odd-weight inputs. Only the four shells 1,3,5,7 need to be assigned.
start = monotonic()
deadline = start + 274
V = [comb(16,j) for j in range(17)]
wt = np.array([i.bit_count() for i in range(65536)], dtype=np.int64)
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def H(l,j):
    return sum((-1)**i*C(j,i)*C(16-j,l-i) for i in range(j+1))
lev = [1,3,5,7]
shell = np.array([[H(l,j) for j in lev] for l in range(17)])
iv = Matrix([[1,0,0,0],*shell[:3].tolist()]).inv()
den = int(ilcm(*(t.q for t in iv)))
iv = np.array(iv*den,dtype=np.int64)
profiles = []
# Individual coefficients of a degree-seven Boolean function are multiples
# of 1/64, by expanding its integer 0/1 Newton polynomial. E|W_16| caps K.
for K in range(170, 1 + 64*sum(V[j]*abs(16-2*j) for j in range(17))//65536):
    rhs = np.array([[K,64*(2*z-1),64*(2*s-16),64*(2*t-120)]
                    for z,s,t in product(range(2), range(17), range(121))]).T
    G = iv @ rhs
    G = G[:,np.all(G % den == 0,axis=0)]//den
    A = shell @ G + 64*np.array(V)[:,None]
    for i in np.flatnonzero(np.all((A % 128 == 0) & (A >= 0)
                                   & (A <= 128*np.array(V)[:,None]),axis=0)):
        profiles.append((tuple(map(int,G[:,i])),tuple(map(int,A[:,i]//128))))

# Local actions on disjoint blocks. Enumerate truth assignments constant on
# their product orbits; never round an orbit-averaged value to a sign.
actions = {}
special = []
def add(name,n,labels,sp=True):
    _,rep,ids = np.unique(labels,return_index=True,return_inverse=True)
    actions[name] = (n,rep,ids,ids[((1<<n)-1)^rep],np.bincount(ids))
    if sp:
        special.append(name)

for n in range(1,17):
    add(f"S{n}",n,wt[:1<<n],False)

for w in range(2,6):
    for b in range(2,16//w+1):
        for inner in (False,True):
            states = w+1 if inner else 1<<w
            if comb(b+states-1,b)>900:
                continue
            n = b*w
            x = np.arange(1<<n)
            tiles = np.array([(x>>(i*w))&((1<<w)-1) for i in range(b)])
            tiles = np.sort(wt[tiles] if inner else tiles,axis=0)
            code = reduce(lambda z,t:z*states+t,tiles,0)
            add(f"{b}x{w}:"+("wt" if inner else "raw"),n,code)

def perm_action(name,n,gens):
    x = np.arange(1<<n)
    moves = [sum(((x>>i)&1)<<p[i] for i in range(n)) for p in gens]
    lab = x.copy()
    while True:
        old = lab.copy()
        for p in moves:
            lab = np.minimum(lab,lab[p])
        if np.array_equal(old,lab):
            break
    if len(np.unique(lab))<=900:
        add(name,n,lab)

for n in range(5,14):
    perm_action(f"D{n}",n,[[(i+1)%n for i in range(n)], [(-i)%n for i in range(n)]])
for v in (4,5,6):
    edges = list(combinations(range(v),2))
    def swap(i,j):
        return j+1 if i==j else j if i==j+1 else i
    perm_action(f"E{v}",len(edges),[
        [edges.index(tuple(sorted((swap(s,j),swap(t,j))))) for s,t in edges]
        for j in range(v-1)])
for r,c in [(3,3),(3,4),(3,5),(4,4)]:
    cells = list(product(range(r),range(c)))
    gens = [[swap(a,j)*c+b for a,b in cells] for j in range(r-1)]
    gens += [[a*c+swap(b,j) for a,b in cells] for j in range(c-1)]
    perm_action(f"G{r}x{c}",r*c,gens)

@lru_cache(None)
def parts(n,k,lo=1):
    if n==0:
        return [()]
    if k==0:
        return []
    return [(f"S{i}",)+tail for i in range(lo,n+1)
            for tail in parts(n-i,k-1,i)]

specs = set()
def record(s):
    if prod(len(actions[a][1]) for a in s)<=900:
        specs.add(tuple(sorted(s)))
for s in parts(16,6):
    record(s)
for i,a in enumerate(special):
    n = actions[a][0]
    for s in parts(16-n,5):
        record((a,)+s)
    for b in special[i:]:
        rem = 16-n-actions[b][0]
        if rem>=0:
            for s in parts(rem,3):
                record((a,b)+s)

def geom(spec):
    rep,bar,sz = (np.array([i],dtype=np.int64) for i in [0,0,1])
    for name in spec:
        n,p,_,b,s = actions[name]
        rep = ((rep[:,None]<<n)+p).ravel()
        bar = (bar[:,None]*len(p)+b).ravel()
        sz = (sz[:,None]*s).ravel()
    return wt[rep],bar,sz

@lru_cache(None)
def local_W(name):
    _,p,ids,_,_ = actions[name]
    x = np.arange(len(ids))
    return np.array([np.bincount(ids,weights=1-2*(wt[x^s]&1)) for s in p],
                    dtype=np.int64)

def walsh(spec):
    return reduce(np.kron,(local_W(name) for name in spec),np.ones((1,1),dtype=np.int64))

def sums(ws):
    a=1
    for w in ws:
        a |= a<<int(w)
    return a

stats = Counter()
jobs = []
for spec in sorted(specs):
    w,bar,sz = geom(spec)
    if np.any(bar==np.arange(len(w))):
        stats["self-complementary orbit"]+=1
        continue
    div = [int(np.gcd.reduce(sz[w==j])) for j in lev]
    allowed = [sums(sz[w==j]) for j in range(8)]
    hits = []
    for g,N in profiles:
        if all(a%b==0 for a,b in zip(g,div)) and all((allowed[j]>>N[j])&1 for j in range(8)):
            hits.append((g,N))
    if hits:
        jobs.append((spec,hits))
    else:
        stats["shell/gcd exclusion"]+=1

# For even orbit representatives x and odd orbits O on shells <8, the
# unique low-degree interpolation has f(x)=sum_O D[x,O]*f(O)/2048.
# The kernel at odd distances 1,3,5,7 is 429,-33,9,-5 and is antipodal.
kernel = [sum(H(j,h) for j in lev) for h in range(1,16,2)]
assert kernel == [8*i for i in [429,-33,9,-5,5,-9,33,-429]]
print("Global profiles",Counter(g[0] for g,N in profiles))
print("Actions tested",len(specs),"initial exclusions",dict(stats),
      "surviving actions",len(jobs),"profile/action pairs",sum(len(h) for _,h in jobs),flush=True)

CAP=24000
@lru_cache(maxsize=6000)
def ways(ws,q):
    a=np.zeros(q+1,dtype=np.int64); a[0]=1
    for w in ws:
        if w<=q:
            a[w:]=np.minimum(CAP+1,a[w:]+a[:-w])
    return a
def binopts(ix,sz,q):
    ix=tuple(sorted((i for i in ix if sz[i]<=q),key=lambda i:-sz[i]))
    def dp(v):
        return ways(tuple(int(sz[i]) for i in v),q)
    empty=((),1)
    n=int(dp(ix)[q])
    opts=[]
    if n<=CAP:
        whole=(ix,1<<q)
        opts.extend([(whole,empty,n,1),(empty,whole,1,n)])
    if len(ix)>=2:
        a,b=ix[::2],ix[1::2]
        u,v=dp(a),dp(b)
        aa=np.flatnonzero((u>0)&(v[::-1]>0))
        bb=q-aa
        ca,cb=int(u[aa].sum()),int(v[bb].sum())
        if ca<=CAP and cb<=CAP:
            A=(a,sum(1<<int(t) for t in aa))
            B=(b,sum(1<<int(t) for t in bb))
            opts.extend([(A,B,ca,cb),(B,A,cb,ca)])
    return opts

# Packed additive signatures: four linear projections modulo 2048, plus
# four exact shell counts. Projection collisions are checked in full.
MASK=sum(2047<<(12*i) for i in range(4))+sum(32767<<(48+16*i) for i in range(4))
GUARD=sum(2048<<(12*i) for i in range(4))+sum(32768<<(48+16*i) for i in range(4))
def pack(v):
    return sum((int(t)%2048)<<(12*i) for i,t in enumerate(v))
def patterns(bin_,sz,key):
    ix,ok=bin_
    suf=[1]*(len(ix)+1)
    for j in range(len(ix)-1,-1,-1):
        s=suf[j+1]; suf[j]=s|(s<<int(sz[ix[j]]))
    out=[]
    def visit(j,t,sg,msk):
        if not ((suf[j]<<t)&ok):
            return
        if j==len(ix):
            out.append((sg,msk))
            return
        i=ix[j]
        visit(j+1,t,sg,msk)
        visit(j+1,t+int(sz[i]),(sg+key[i])&MASK,msk|(1<<i))
    visit(0,0,0,0)
    return out
def side(opts,sz,key,k):
    a=[(0,0)]
    for o in opts:
        b=patterns(o[k],sz,key)
        a=[((x+y)&MASK,i|j) for x,i in a for y,j in b]
    return a

def hunt(spec,hits):
    w,bar,sz=geom(spec)
    odd=np.flatnonzero((w<8)&(w%2==1))
    even=np.flatnonzero((w%2==0)&((w<8)|((w==8)&(np.arange(len(w))<bar))))
    lo=np.flatnonzero((w%2==1)&(w<=7))
    ow=w[odd]; os=tuple(map(int,sz[odd]))
    W=D=R=None
    for g,N in hits:
        if monotonic()>deadline:
            return
        q=[min(N[l],V[l]-N[l]) for l in lev]
        sg=np.array([-1 if N[l]<=V[l]-N[l] else 1 for l in lev])
        b=sg[(ow-1)//2]
        options=[binopts(tuple(map(int,np.flatnonzero(ow==l))),os,t) for l,t in zip(lev,q)]
        best=None; bestcost=2*CAP+1
        for o in product(*options):
            u,v=prod(z[2] for z in o),prod(z[3] for z in o)
            if max(u,v)<=CAP and u+v<bestcost:
                best,bestcost=o,u+v
        if best is None:
            stats["enumeration cap"]+=1
            continue
        if D is None:
            W=walsh(spec)
            a=W[np.ix_(even,lo)]@W[np.ix_(lo,odd)]
            assert not np.any(a%8)
            D=a//8
            rng=np.random.default_rng(20261204)
            R=rng.integers(0,2048,size=(4,len(even)),dtype=np.int64)
        rhs=2048-D@b
        if np.any(rhs%2):
            stats["odd residue exclusion"]+=1
            continue
        proj=(R@D)*(-b)
        target=pack(R@(rhs//2))+sum(t<<(48+16*i) for i,t in enumerate(q))
        key=[pack(proj[:,i])+(os[i]<<(48+16*((int(ow[i])-1)//2))) for i in range(len(odd))]
        L=side(best,os,key,0)
        tab={}
        for h,m in L:
            tab.setdefault(h,[]).append(m)
        checked=0
        interrupted=False
        for h,m in side(best,os,key,1):
            for m1 in tab.get((GUARD+target-h)&MASK,()):
                checked+=1
                if checked>12000 or (checked%256==0 and monotonic()>deadline):
                    interrupted=True
                    break
                x=m|m1
                so=b*np.array([1-2*((x>>i)&1) for i in range(len(odd))])
                se=D@so
                if np.any(abs(se)!=2048):
                    continue
                truth=np.zeros(len(w),dtype=np.int64)
                truth[odd]=so; truth[even]=se//2048
                truth[bar[odd]]=-so; truth[bar[even]]=-truth[even]
                numer=W@truth
                deg=int(w[numer!=0].max())
                score=int(sz[w==1]@numer[w==1])
                assert deg<=7 and 64*score==65536*g[0] and score**2>deg*65536**2
                print("STRICT TABLE",spec,"positive orbit bitmap",
                      hex(sum(1<<int(i) for i in np.flatnonzero(truth==1))),
                      "degree",deg,"singleton numerator /65536",score,flush=True)
                return True
            if interrupted:
                break
        stats["collision cap" if interrupted else "exact completion exclusion"]+=1
        if g==(170,-398,510,-346) and not interrupted:
            stats["exact completion exclusion, named profile"]+=1
    return False

# Try all small orbit models first; prefer the named 85/32 profile at each.
jobs.sort(key=lambda z:(prod(len(actions[a][1]) for a in z[0]),z[0]))
done=0
for spec,hits in jobs:
    hits.sort(key=lambda z:z[0]!=(170,-398,510,-346))
    if hunt(spec,hits):
        break
    if monotonic()>deadline:
        break
    done+=1
print("Completed action jobs",done,"of",len(jobs),"counts",dict(stats),
      "seconds",round(monotonic()-start,1))
```
