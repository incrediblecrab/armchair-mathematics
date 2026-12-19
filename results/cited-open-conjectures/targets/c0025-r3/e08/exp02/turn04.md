```python
from fractions import Fraction as Q
from itertools import combinations
from math import lcm, log2
import random, time
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
try:
    from threadpoolctl import threadpool_limits
    limit = threadpool_limits(limits=1)
except ImportError:
    pass

# Only frame-free elements fixing a point in one of the first two orbits
# remain to be counted. Their two first moments are known exactly from turn 3.
start = time.monotonic()
G = 2**21*3**9*5**4*7**2*11*13*23
pos = [Q(836232266842163,2824576634880000), Q(61146745375783,256779694080000)]
missing = [Q(31346,91125), Q(101201,273375)]
I = np.eye(24,dtype=np.int32)
E = 8*I
idx = np.arange(24,dtype=np.int32)
wt = 1<<idx
def bits(w):
    return [j for j in range(24) if w>>j&1]
def vec(w):
    return np.array([w>>j&1 for j in range(24)],dtype=np.int32)
def mul(a,b):
    return a@b//8

words = [0]
poly = sum(1<<j for j in (11,9,7,6,5,1,0))
for j in range(12):
    u = poly<<j
    u |= (u.bit_count()%2)<<23
    words += [v^u for v in words]
octads = sorted(w for w in words if w.bit_count()==8)
odd = np.ones(24,dtype=np.int32)
odd[0] = -3
raw = np.vstack([E,4*(I[1:]-I[0]),[2*vec(words[1<<i]) for i in range(12)],odd])
BM = hermite_normal_form(Matrix(raw.T)).T
B = np.array(BM,dtype=np.int32)
Bi = np.array(8*BM.inv(),dtype=np.int32)
assert np.array_equal(B@Bi,E)
T = E[[(i+1)%23 for i in range(23)]+[23]]
J = E[[23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0]]
D = np.diag(8*(1-2*vec(octads[0])))
X = E.copy()
for w in [15]+[w^15 for w in octads if w&15==15]:
    ij = bits(w)
    X[np.ix_(ij,ij)] -= 4
X[:4] *= -1
for h in (T,J,D,X):
    assert np.array_equal(h@h.T,64*I) and not (B@h@Bi%64).any()
blocks = []
for d in range(2):
    t = E
    for i in range(23):
        blocks.append(mul(mul(mul(t,J),D if d else E),X))
        t = mul(t,T)

shell = []
for i,j in combinations(range(24),2):
    shell.extend([4*(I[i]+I[j]),4*(I[i]-I[j])])
s8 = np.array([[1-2*(m>>j&1) for j in range(8)]
               for m in range(0,256,2) if m.bit_count()%2==0],dtype=np.int32)
S = [np.array(shell)]
for w in octads:
    A = np.zeros((64,24),dtype=np.int32)
    A[:,bits(w)] = 2*s8
    S.append(A)
sg = np.array([1-2*vec(w) for w in words])
for i in range(24):
    A = sg.copy()
    A[:,i] *= -3
    S.append(A[A[:,0]>0])
S = np.concatenate(S)
Sf = S.astype(np.float32)
mins = np.zeros(1<<24,dtype=bool)
mins[((S@Bi//8)&1)@wt] = True
assert mins.sum()==len(S)==98280

def fixed(x):
    Y = B@x@Bi
    assert not (Y%64).any()
    piv = {}
    vs = np.array([0],dtype=np.int32)
    for i,r in enumerate((((Y//64)&1)^I)@wt):
        z,u = int(r),1<<i
        while z:
            p = z.bit_length()-1
            if p not in piv:
                piv[p] = z,u
                break
            v,w = piv[p]
            z,u = z^v,u^w
        if not z:
            vs = np.concatenate([vs,vs^u])
    a = int(mins[vs].sum())
    b = 0
    for t in range(0,len(vs),8192):
        r = ((vs[t:t+8192,None]>>idx)&1)@B
        b += int((((r*r).sum(axis=1)//16)&1).sum())
    return a,b,len(vs)-1-a-b

def powers(x):
    ps = [E]
    while True:
        y = mul(ps[-1],x)
        if abs(int(y.trace()))==192:
            sign = int(y[0,0])//8
            assert np.array_equal(y,sign*E)
            return ps,sign
        ps.append(y)
        assert len(ps)<100

def key_for(ps,sign,k):
    n = len(ps)
    tr = tuple((sign**(k*j//n))*int(ps[k*j%n].trace())//8 for j in range(1,25))
    return n//k,min(tr,tuple((-v if i%2==0 else v) for i,v in enumerate(tr)))

rng = random.Random(274325)
seen = set()
reps = {}
for _ in range(1600):
    word = tuple(rng.randrange(46) for _ in range(rng.randrange(5,13)))
    x = E
    for e in word:
        x = mul(x,blocks[e])
    ps,sign = powers(x)
    n = len(ps)
    for k in range(1,n):
        if n%k or not ((n//k)&(n//k-1)): continue
        key = key_for(ps,sign,k)
        if key in seen: continue
        seen.add(key)
        f = fixed(ps[k])
        if not f[2] and (f[0] or f[1]):
            reps[key] = (ps[k],word,k,f)
print("TARGETS (projective order, eight signed traces, fixed triple):",
      [(n,tr[:8],v[3]) for (n,tr),v in sorted(reps.items())],flush=True)

class Budget(Exception):
    pass
def extend(piv,rows):
    piv = piv.copy()
    ks = []
    for k,r in enumerate(rows):
        v = r%101
        for p,z in sorted(piv.items()):
            v = (v-v[p]*z)%101
        nz = np.flatnonzero(v)
        if len(nz):
            p = int(nz[0])
            piv[p] = v*pow(int(v[p]),-1,101)%101
            ks.append(k)
        if len(piv)==24: break
    return piv,ks

def relations(A,p):
    piv = {}
    rel = []
    for i,r in enumerate(A):
        v = r.copy()%p
        u = np.eye(len(A),dtype=np.int32)[i]
        while np.any(v):
            j = int(np.flatnonzero(v)[0])
            if j not in piv:
                h = pow(int(v[j]),-1,p)
                piv[j] = v*h%p,u*h%p
                break
            b,c = piv[j]
            h = v[j]
            v,u = (v-h*b)%p,(u-h*c)%p
        if not np.any(v):
            rel.append(u)
    return np.array(rel,dtype=np.int32)

def central(x,deadline):
    def clock():
        if time.monotonic()>deadline: raise Budget
    ps,sign = powers(x)
    n = len(ps)
    diag = []
    for z in ps[1:n//2+1]:
        a = Sf@(z.astype(np.float32)/8)
        d = np.einsum("ij,ij->i",Sf,a)
        assert np.all(d==d.astype(np.int8))
        diag.append(d.astype(np.int8))
    # Integral dot products are exact in float32 (norms squared are 32).
    hashes = np.zeros(len(S),dtype=np.uint64)
    for d in diag:
        hashes = hashes*np.uint64(1000003)+(d.astype(np.int32)+32).astype(np.uint64)
    _,first,counts = np.unique(hashes,return_index=True,return_counts=True)
    seeds = list(map(int,first[np.argsort(counts,kind="stable")[:16]]))
    seeds += random.Random(32589).sample(range(len(S)),18)
    data = []
    for seed in seeds:
        ix = np.flatnonzero(hashes==hashes[seed])
        for d in diag:
            ix = ix[d[ix]==d[seed]]
        data.append((seed,ix,np.array([S[seed]@z//8 for z in ps[:24]])))
    R = []
    piv = {}
    stages = []
    dotcache = []
    while len(R)<24:
        clock()
        best = None
        for seed,ix,orb in data:
            pp,ks = extend(piv,orb)
            if not ks: continue
            plus,neg = ix,ix
            for z in dotcache:
                plus = plus[z[plus]==z[seed]]
                neg = neg[z[neg]==-int(z[seed])]
            count = len(plus)+len(neg)
            assert count
            score = log2(1+count)/len(ks)
            if best is None or score<best[0]:
                best = score,pp,ks,seed,orb,plus,neg
        assert best is not None
        _,piv,ks,seed,orb,plus,neg = best
        cp = np.vstack([S[plus],-S[neg]])
        stages.append((seed,ks,len(R),cp))
        for r in orb[ks]:
            R.append(r)
            dotcache.append((Sf@r.astype(np.float32)).astype(np.int8))
    R = np.array(R)
    Rb = R@Bi//8
    inv = Matrix(Rb).inv(method="DM")
    den = lcm(*(int(z.q) for z in inv))
    adj = np.array(inv*den,dtype=np.int64)
    assert np.array_equal(adj@Rb,den*I.astype(np.int64))
    rel = {}
    for off in [s[2] for s in stages[1:]]:
        rel[off] = [(p,U) for p in (2,3,5) if len(U:=relations(Rb[:off],p))]

    def prep(s):
        if s==-1 and any(z.trace() for z in ps[1::2]): return None
        if s==-1 and n%2: return None
        P = []
        for seed,ks,off,cp in stages:
            ix = np.arange(len(S))
            for k,d in enumerate(diag,1):
                ix = ix[d[ix]==s**k*int(d[seed])]
            if not len(ix): return None
            c = np.vstack([S[ix],-S[ix]])
            P.append((c,[s**k*ps[k] for k in ks],R[:off]@S[seed]))
        return P

    def complete(t,V,P,y):
        clock()
        if t==len(stages):
            N = adj@(V@Bi//8)
            if (N%den).any(): return None
            A = Bi@(N//den)@B
            if np.abs(A).max()>8: return None
            if np.array_equal(A@A.T,64*I) and np.array_equal(x@A,A@y):
                return A.astype(np.int32)
            return None
        if len(V) in rel:
            VB = V@Bi//8
            if any((U@VB%p).any() for p,U in rel[len(V)]): return None
        c,ys,dots = P[t]
        for z,d in zip(V,dots):
            c = c[c@z==d]
            if not len(c): return None
        for u in c:
            W = np.array([u@z//8 for z in ys])
            A = complete(t+1,np.vstack([V,W]),P,y)
            if A is not None: return A
        return None

    P = prep(1)
    gens = []
    order = 1
    # Compute each stabilizer index as a seed orbit size. A rejected
    # candidate is discarded only after a full lattice-extension test.
    for t in reversed(range(len(stages))):
        clock()
        seed,ks,off,c = stages[t]
        loc = {v.tobytes():j for j,v in enumerate(c)}
        root = loc[S[seed].tobytes()]
        parent = list(range(len(c)))
        size = [1]*len(c)
        bad = [False]*len(c)
        def find(i):
            while parent[i]!=i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i
        def join(A):
            cs = c@A//8
            for i,z in enumerate(cs):
                u,v = find(i),find(loc[z.tobytes()])
                if u==v: continue
                if size[u]<size[v]: u,v = v,u
                parent[v] = u
                size[u] += size[v]
                bad[u] |= bad[v]
        if t==0: gens.append(-E)
        for A in gens: join(A)
        for j,u in enumerate(c):
            z = find(j)
            if z==find(root) or bad[z]: continue
            W = np.array([u@ps[k]//8 for k in ks])
            A = complete(t+1,np.vstack([R[:off],W]),P,x)
            if A is None:
                bad[z] = True
            else:
                assert np.array_equal(S[seed]@A//8,u)
                gens.append(A)
                join(A)
                assert not bad[find(root)]
        order *= size[find(root)]
    assert order%2==0
    anti = prep(-1)
    hasanti = anti is not None and complete(0,R[:0],anti,-x) is not None
    C = (order//2)*(1+int(hasanti))
    assert C%n==0 and G%C==0
    return C

for (n,tr),(x,word,k,f) in sorted(reps.items(),key=lambda z:-z[0][0]):
    if time.monotonic()-start>267: break
    try:
        C = central(x,min(start+280,time.monotonic()+22))
    except Budget:
        print("DEFER",n,tr[:8],word,k,f,flush=True)
        continue
    for i in range(2):
        if f[i]:
            pos[i] += Q(1,C)
            missing[i] -= Q(f[i],C)
    assert min(missing)>=0
    print("CLASS",n,tr[:8],"word",word,"power",k,"fix",f,"C",C,
          "residual moments",*[str(v) for v in missing],flush=True)
print("RESIDUAL MOMENTS",*[str(v) for v in missing])
for i in range(2):
    print("DELTA INTERVAL",i,[str(1-pos[i]-missing[i]),str(1-pos[i])])
    if not missing[i]:
        print("EXACT",i,1-pos[i],(1-pos[i])*G)
```
