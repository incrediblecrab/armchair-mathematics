```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import time, random, math, collections
from fractions import Fraction as F
import numpy as np
import networkx as nx
from scipy.optimize import linprog

start = time.monotonic()
rng = random.Random(5217391)
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
u,v = np.array(E).T
aut = np.array([[ix[tuple(sorted((f[a],f[b])))] for a,b in E]
                for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
cycles = []
def dfs(s,path,used):
    a = path[-1]
    for b in G[a]:
        if b==s and len(path)>=3 and path[1]<a:
            cycles.append([ix[tuple(sorted(e))] for e in zip(path,path[1:]+[s])])
        elif b>s and not (used>>b & 1):
            dfs(s,path+[b],used | (1<<b))
for s in G:
    dfs(s,[s],1<<s)
C = np.zeros((len(cycles),30),dtype=np.int16)
for i,c in enumerate(cycles):
    C[i,c]=1
at = [np.flatnonzero(C[:,e]) for e in range(30)]
size = C.sum(axis=1)
cm = np.array([sum(1<<e for e in c) for c in cycles],dtype=np.uint32)
pow2 = 1<<np.arange(30,dtype=np.int64)
M = ((np.arange(4096)[None,:] >> np.arange(12)[:,None]) & 1).astype(np.int16)
S = 1-2*M
xor = M[u]^M[v]
O = M[u]*M[v]
cutmask = (pow2@xor[:,:2048]).astype(np.uint32)
pc = np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
def pop(x):
    return pc[x&65535]+pc[x>>16]

# First check for an infinite family with BOTH optimum certificates lifting:
# a mask and its complement add marginal one everywhere and total two.
L0 = np.array([2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1])
z = np.array([0,-1,-1,0,-1,-1,-2,-1,-1,-1,-1,-2])
w = np.array([0,0,0,0,0,2,0,2,2,0,2,2,0,0,0,0,0,2,2,0,2,2,2,0,2,2,2,2,2,2])
ids0 = [440,575,1174,1186,1214,1344,1456,1472,2368,2573,2575,2625]
x0 = np.array([1,3,1,1,2,1,2,2,3,1,2,3])
D0 = xor^(L0%2)[:,None]
assert np.all(S[:,ids0]@x0==4) and np.all(D0[:,ids0]@x0<=4*L0)
assert sum(x0)==22 and min(z@S+w@D0)>=8 and sum(z)+w@L0==44
s0 = C@L0
t7,t4 = np.flatnonzero(s0==7),np.flatnonzero(s0==4)
dirs = np.flatnonzero((z@S[:,:2048]==0)&(w@D0[:,:2048]==8))
good = []
for m in dirs:
    d = D0[:,m]
    i7 = t7[C[t7]@d==1]
    i4 = t4[C[t4]@d==0]
    if len(i7) and len(i4):
        good.append((int(d.sum()),int(m),int(i7[0]),int(i4[0])))
print("base k=2, exact T=11/2; optimum-preserving complementary directions",len(dirs),
      "also preserving odd girth 2k+3 and ordinary girth four",len(good),flush=True)
if good:
    _,m,i,j = min(good)
    print("infinite family: base L",L0.tolist(),"mask",m,"increment L by twice indicators on",
          np.flatnonzero(D0[:,m]).tolist(),"persistent shortest odd/even core cycles",
          cycles[i],cycles[j],"dual z,w,h",z.tolist(),w.tolist(),8,flush=True)

# Seek hard profiles by quotienting out such complementary pairs, now WITHOUT
# requiring optimality. For a cut failure mask d, subtracting 2t*d reduces k by
# t iff positivity and ALL the reduced odd-cycle bounds hold. Test the 2048
# distinct d's, ruling them out by short edges and then exact cycle sums.
def peel(k,L,s,p):
    g = 2*k+3
    oc = np.flatnonzero(s%2==1)
    oc = oc[np.argsort(s[oc],kind="stable")]
    oe = cm[oc]
    slack = (s[oc]-g)//2
    nedge = size[oc]
    dm = cutmask^np.uint32(pow2@p)
    def find(t):
        short = np.uint32(pow2@(L<=2*t))
        cand = np.flatnonzero((dm&short)==0)
        if not len(cand): return
        lim = 1+slack//t
        relevant = np.flatnonzero(lim<nedge)
        for pos,i in enumerate(relevant):
            if len(cand)<=16:
                rest = relevant[pos:]
                for m in cand:
                    if np.all(pop(oe[rest]&dm[m])<=lim[rest]):
                        return int(m)
                return
            cand = cand[pop(dm[cand]&oe[i])<=lim[i]]
        if len(cand): return int(cand[0])
    t = k-2
    while t:
        m = find(t)
        if m is not None:
            d = xor[:,m]^p
            R = np.minimum(L-2*t*d,2*(k-t)+p)
            ss = C@R
            assert np.all(R>=1) and np.all(R%2==p)
            assert ss[oc].min()>=2*(k-t)+3
            return k-t,R,ss
        t//=2

def tighten(k,L,style):
    L = L.copy()
    p = L%2
    s = C@L
    odd = s%2==1
    if not odd.any(): return
    g = 2*k+3
    assert min(s[odd])>=g
    floors = [2-p]
    if style:
        mid = np.array([(g+2)//3 if style==1 else rng.randint(1,(2*g)//3) for _ in E])
        floors.insert(0,mid+(p-mid)%2)
    order = list(range(30))
    for floor in floors:
        rng.shuffle(order)
        for e in order:
            delta = int(L[e]-floor[e])
            if delta<=0: continue
            idx = at[e]
            j = idx[odd[idx]]
            if len(j): delta = min(delta,int(min(s[j]))-g)
            if delta:
                L[e]-=delta
                s[idx]-=delta
    return L,s

def rat(xs):
    fs = [F(float(x)).limit_denominator(10**7) for x in xs]
    d = math.lcm(*(x.denominator for x in fs))
    return np.array([x.numerator*(d//x.denominator) for x in fs],dtype=object),d

def exact(L,s):
    p = L%2
    D = xor^p[:,None]
    allowed = np.flatnonzero(~np.any(O[L==1],axis=0))
    n = len(allowed)
    r = linprog(-np.ones(n),A_eq=S[:,allowed],b_eq=np.ones(12),
                A_ub=D[:,allowed],b_ub=L,bounds=(0,None),method="highs-ds")
    assert r.success,r.message
    idx = np.flatnonzero(r.x>1e-10)
    ids = allowed[idx]
    x,d = rat(r.x[idx])
    y,h = rat(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    z,w = y[:12],y[12:]
    assert min(x)>=0 and min(w)>=0 and np.all(S[:,ids]@x==d)
    assert np.all(D[:,ids]@x<=d*L.astype(object))
    assert np.all(z@S[:,allowed]+w@D[:,allowed]>=h)
    T = F(sum(x),d)
    assert T==F(sum(z)+w@L,h) and T<=min(s[s%2==1])
    return T,(d,list(zip(map(int,ids),map(int,x))),h,list(map(int,y)))

bylen = {j:np.flatnonzero(size==j).tolist() for j in range(3,13)}
ks = [3,4,5,6,7,8,9,10,11,12,16,20,24,28,29,31,64]
seen = set()
terminal = {}
stats = collections.Counter()
irred = collections.Counter()
minima = {}
best = None
maxirred = 0
for it in range(18000):
    if time.monotonic()-start>247: break
    k = ks[it%len(ks)]
    g = 2*k+3
    p = np.array([rng.randrange(2) for _ in E])
    if rng.randrange(4)==0:
        sw = np.array([rng.randrange(2) for _ in range(12)])
        p = (L0%2)^sw[u]^sw[v]
    L = 2*k+p
    kind = rng.randrange(5)
    if kind<3:
        # Plant a *long core cycle*, tight in weighted odd girth, often using
        # only unit and double edges: exactly the regime where peeling fails.
        lengths = [j for j in range(3,13) if j<=g]
        if kind==0: lengths = [j for j in lengths if j>=min(11,(g+1)//2)]
        size0 = rng.choice(lengths)
        c = cycles[rng.choice(bylen[size0])]
        a = [g//size0]*size0
        for j in rng.sample(range(size0),g%size0): a[j]+=1
        L[c]=a
    ans = tighten(k,L,rng.randrange(3))
    if ans is None: continue
    L,s=ans
    key=(k,min(map(bytes,L.astype(np.uint8)[aut])))
    if key in seen: continue
    seen.add(key)
    kk=k
    stats["outside_girth_theorem"]+=int(s.min()<g)
    while kk>2:
        out=peel(kk,L,s,L%2)
        if out is None: break
        stats["verified_peels"]+=1
        kk,L,s=out
    if kk==2:
        stats["certified_via_k2"]+=1
        continue
    # If g>60, a fractional packing of failure cuts of total g supported on
    # <=30 cuts has a coefficient >2, hence a legal one-step peel must exist.
    assert 2*kk+3<=60
    stats["certified_via_irreducible"]+=1
    key=(kk,min(map(bytes,L.astype(np.uint8)[aut])))
    if key in terminal: continue
    T,cert=exact(L,s)
    terminal[key]=T
    irred[kk]+=1
    gap=T-(2*kk+1)
    if kk not in minima or gap<minima[kk]: minima[kk]=gap
    if kk>maxirred:
        maxirred=kk
        print("largest one-step-irreducible k so far",kk,"girth,odd girth,T",
              int(s.min()),int(min(s[s%2==1])),T,"L",L.tolist(),flush=True)
    if best is None or gap<best[0]:
        best=(gap,kk,T,L.tolist())
    if gap<0:
        print("COUNTEREXAMPLE",best,"odd girth",min(s[s%2==1]),"primal/dual",cert,flush=True)
        break
print("distinct starting profiles",len(seen),"counts",dict(stats),
      "distinct exact nonpeelable terminals",sorted(irred.items()),
      "min T-(2k+1) for each terminal k",sorted(minima.items()),"best",best,flush=True)
```
