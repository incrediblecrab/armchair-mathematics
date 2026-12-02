```python
import itertools, math, random, shutil
import numpy as np
from fractions import Fraction
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
from sympy.combinatorics import Permutation, PermutationGroup

# Construct the actual four embeddings inside the isometry group of the
# Leech lattice. A coordinate frame is represented by 8e_0 modulo 2L.
# Its stabilizer is monomial. Intersecting with the specified vector
# stabilizers gives exactly M23 or M22, not a candidate table fusion.
rng = random.Random(30519)
I = np.eye(24, dtype=np.int64)
E = 8*I
a = list(range(1,23))+[0,23]
b = list(range(24))
for cyc in [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]:
    for x,y in zip(cyc,cyc[1:]+cyc[:1]):
        b[x-1] = y-1
s = [23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0]
def pm(p): return E[:,list(p)]
A,B,S = map(pm,(a,b,s))
def rot(k): return pm([(i+k)%23 for i in range(23)]+[23])
def compose(x,y): return (x@y)//8
def act(x,v): return (x@v)//8
def bits(v): return sum(int(z%2)<<i for i,z in enumerate(v))
def permword(w,p): return sum(((w>>i)&1)<<p[i] for i in range(24))

for exps in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
    gen = sum(1<<i for i in exps)
    rows = [(gen<<i) | (1<<23) for i in range(12)]
    code = [0]
    for r in rows: code += [w^r for w in code]
    cs = set(code)
    if all(permword(w,p) in cs for w in rows for p in (a,b,s)): break
else: raise ValueError("M24 generators do not preserve either Golay code")
assert len(cs)==4096 and min(w.bit_count() for w in cs if w)==8
def vec(w): return np.array([w>>i&1 for i in range(24)], dtype=np.int64)
one = np.ones(24,dtype=np.int64)
u = one-4*I[:,23]
w = one+4*I[:,23]
cols = [u]+[2*vec(r) for r in rows]+[4*(I[:,i]-I[:,23]) for i in range(23)]+[E[:,23]]
L = np.array(hermite_normal_form(Matrix(np.column_stack(cols))).tolist(),dtype=np.int64)
Li = np.array((8*Matrix(L).inv()).tolist(),dtype=np.int64)
assert np.array_equal(Li@L,E)
frame = bits(Li[:,0])
def modcols(g):
    m = Li@g@L
    assert not np.any(m%64), "not a lattice isometry"
    return [bits(col) for col in (m//64).T]
def lookup(g):
    c = modcols(g)
    out = np.zeros((3,256),dtype=np.uint32)
    for k in range(3):
        for j in range(8):
            n = 1<<j
            out[k,n:2*n] = out[k,:n]^np.uint32(c[8*k+j])
    return out
def apply(t,x): return t[0,x&255]^t[1,(x>>8)&255]^t[2,x>>16]

tetrad = 15
sextet = [tetrad]+[z^tetrad for z in code if z.bit_count()==8 and z&tetrad==tetrad]
assert len(sextet)==6 and sum(sextet)==(1<<24)-1
X = E.copy()
for block in sextet:
    inds = np.flatnonzero(vec(block))
    X[np.ix_(inds,inds)] -= 4
    if not block & (1<<23): X[inds,:] *= -1
assert np.array_equal(X@X,8*E) and np.array_equal(act(X,u),u)
modcols(X)

P23 = PermutationGroup([Permutation(p) for p in (a,b)])
assert P23.order()==10200960
cand = [compose(rot(-b[i]),compose(B,rot(i))) for i in range(23)]
gen22, size = [],1
for g in cand:
    q = PermutationGroup([Permutation(list(map(int,h.argmax(axis=0)))) for h in gen22+[g]]).order()
    if q>size: gen22.append(g); size=q
    if size==443520: break
assert size==443520
gen23 = [A,B]

def nonmon(g): return np.count_nonzero(g)>24
def co3extras():
    ans=[]
    for attempt in range(30000):
        g=E
        for k in range(rng.randrange(2,8)):
            d=1-2*vec(rng.choice(code))
            p=compose(rot(rng.randrange(23)), rng.choice([B,S,E]))
            g=compose(X,compose(p,d[:,None]*g))
        v=act(g,w)
        if sorted(abs(v)) != [1]*23+[5]: continue
        i=int(np.argmax(abs(v)))
        if i!=23: g=compose(compose(S,rot(-i)),g)
        v=act(g,w)
        signs=np.sign(v)
        assert bits(signs<0) in cs
        g=signs[:,None]*g
        if nonmon(g) and not any(np.array_equal(g,h) for h in ans):
            assert np.array_equal(act(g,w),w)
            modcols(g)
            ans.append(g)
            if len(ans)==3: return ans
    raise RuntimeError("no Co3 generators found")
g3 = gen23+co3extras()
def pairextras(v):
    ans=[]
    steps=g3+[h.T.copy() for h in g3]
    g=E
    for attempt in range(300000):
        g=compose(rng.choice(steps),g)
        y=act(g,v)
        pos=np.flatnonzero(y!=1)
        if len(pos)!=1 or pos[0]==23 or y[pos[0]]!=v[0]: continue
        h=compose(rot(-int(pos[0])),g)
        if nonmon(h) and not any(np.array_equal(h,k) for k in ans):
            assert np.array_equal(act(h,v),v) and np.array_equal(act(h,w),w)
            ans.append(h)
            if len(ans)==3: return ans
        g=E
    raise RuntimeError("no pair-stabilizer generators found")

jobs=[
    ("HS",gen22+pairextras(one+4*I[:,0]),44352000,443520),
    ("McL",gen22+pairextras(one-4*I[:,0]),898128000,443520),
    ("Co3",g3,495766656000,10200960),
    ("Co2",gen23+[X],42305421312000,10200960)]
print("frame id",frame,"compiler",shutil.which("g++"),flush=True)

# For each class of H count fixed frames. If G acts on G/H then
# 1-delta = (1/|H|) sum_{h in H} 1/fix(h), by double counting with
# weight 1/fix(h). This handles fusion between source classes automatically.
def order(p):
    z=0; n=1
    for i in range(24):
        if z>>i&1: continue
        j=i; c=0
        while not (z>>j&1):
            z|=1<<j; c+=1; j=p[j]
        n=math.lcm(n,c)
    return n
# M23 has one rational class per order. Weights follow by counting
# incident (element, fixed letter) pairs using the M24 class table.
atlas24=[(1,244823040,24),(2,21504,8),(3,1080,6),(4,128,4),(5,60,4),
         (6,24,2),(7,42,3),(7,42,3),(8,16,2),(11,11,2),
         (14,14,1),(14,14,1),(15,15,1),(15,15,1),(23,23,1),(23,23,1)]
weights23={}; weights22={}
for o,c,f in atlas24:
    n=244823040//c
    weights23[o]=weights23.get(o,0)+n*f//24
    weights22[o]=weights22.get(o,0)+n*f*(f-1)//(24*23)
weights22={o:m for o,m in weights22.items() if m}
assert sum(weights22.values())==443520 and sum(weights23.values())==10200960

# M22 has two classes of order 4. Separate them by real conjugacy orbits
# rather than assuming this distinction disappears in either supergroup.
def source_reps(gens,weights,split):
    perms=[bytes(map(int,g.argmax(axis=0))) for g in gens]
    def comp(p,q): return q.translate(p+bytes(range(24,256)))
    e=bytes(range(24)); cur=e
    reps={1:(e,1)}
    four_seen=set()
    for trial in range(200000):
        cur=comp(rng.choice(perms),cur); o=order(cur); key=o
        if split and o==4:
            if cur in four_seen: continue
            orbit={cur}; stack=[cur]
            while stack:
                x=stack.pop()
                for p in perms:
                    pi=bytes(p.index(i) for i in range(24))
                    y=comp(p,comp(x,pi))
                    if y not in orbit: orbit.add(y); stack.append(y)
            key="4."+str(len(reps))
            reps[key]=(cur,len(orbit)); four_seen.update(orbit)
        elif o not in reps: reps[o]=(cur,weights[o])
        if sum(m for _,m in reps.values())==sum(weights.values()): break
    assert sum(m for _,m in reps.values())==sum(weights.values())
    return [(str(k),p,m,lookup(pm(p))) for k,(p,m) in reps.items()]
sources={443520:source_reps(gen22,weights22,True),
         10200960:source_reps(gen23,weights23,False)}

art={"L":L,"Li":Li,"frame":np.array(frame),"gen22":np.array(gen22)}
for name,gens,N,hsize in jobs:
    want=N//hsize
    seen=np.zeros(1<<24,dtype=bool); seen[frame]=True
    front=np.array([frame],dtype=np.uint32)
    tables=[lookup(g) for g in gens]
    while len(front):
        more=[]
        for t in tables:
            v=apply(t,front); v=v[~seen[v]]
            seen[v]=True; more.append(v)
        front=np.concatenate(more)
    orb=np.flatnonzero(seen).astype(np.uint32)
    print(name,"frame orbit",len(orb),"expected",want,flush=True)
    if len(orb)!=want: continue
    fixed=[]
    for k,p,m,t in sources[hsize]:
        fix=sum(int(np.count_nonzero(apply(t,z)==z)) for z in np.array_split(orb,16))
        assert fix>0
        fixed.append((k,m,fix))
    non=sum(Fraction(m,hsize*f) for _,m,f in fixed)
    D=(1-non)*N
    assert D.denominator==1
    print(name,"(H-order key, source mass, fixed frames)",fixed,
          "D",int(D),"order",N,"delta",1-non,"margin",int(325*D-89*N),flush=True)
    art[name]=np.array(gens)
np.savez_compressed("sporadic_frame_generators.npz",**art)
```
