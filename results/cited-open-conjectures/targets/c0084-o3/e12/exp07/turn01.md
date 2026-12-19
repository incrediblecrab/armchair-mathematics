```python
import hashlib, pathlib, runpy, tempfile

source = r'''
import hashlib, itertools, json
from functools import lru_cache
import numpy as np

# t_p h acts by X -> p+hX. Signed permutations h are encoded by rows.
E = (1,2,3)
O = (0,0,0)
H0 = (-1,-2,-3)
S = ((-2,-1,3),(2,1,3),(1,3,2),(1,2,-3))
B = ((1,1,0),O,O,O)
N = ((-1,-1,0),(1,-1,0),(0,1,-1),(0,0,1))
def act(h,v):
    return tuple((1 if j>0 else -1)*int(v[abs(j)-1]) for j in h)
def mul(h,g):
    return act(h,g)
def add(p,q):
    return tuple(x+y for x,y in zip(p,q))
def dot(p,q):
    return sum(x*y for x,y in zip(p,q))
def positive(v):
    return next(x for x in v if x)!=0 and next(x for x in v if x)>0

F = sorted(tuple(a*b for a,b in zip(p,s))
           for p in itertools.permutations(E) for s in itertools.product((-1,1),repeat=3))
ix = {h:i for i,h in enumerate(F)}
h1 = ix[E]
roots = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),
         (1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]
R = np.array(roots,dtype=np.int16)
cor = [tuple(x*(2 if dot(v,v)==1 else 1) for x in v) for v in roots]

# Guard cells make any first escape detectable, including at a prefix.
A = 10
side = 2*A+3
volume = side**3
P = np.array([p for p in itertools.product(range(-A,A+1),repeat=3)
              if sum(p)%2==0],dtype=np.int16)
pi = {tuple(p):j for j,p in enumerate(P.tolist())}
stride = np.array([side**2,side,1],dtype=np.int32)
addr = (P.astype(np.int32)+A+1)@stride
def pack(m):
    a = np.zeros(volume,dtype=np.uint8)
    a[addr] = m
    return int.from_bytes(np.packbits(a,bitorder='little').tobytes(),'little')
def unpack(b):
    a = np.frombuffer(b.to_bytes((volume+7)//8,'little'),dtype=np.uint8)
    return np.unpackbits(a,bitorder='little')[addr].astype(bool)
inside = pack(True)
neg = []
for h in F:
    inv = next(g for g in F if mul(h,g)==E)
    neg.append([not positive(act(inv,r)) for r in roots])
length = np.array([np.abs(P@R.T-np.array(row,dtype=np.int16)).sum(axis=1)
                   for row in neg],dtype=np.int16)

# A right simple step is reduced iff the transformed simple affine root
# has positive constant term, or zero constant and positive finite root.
trans = []
for s in range(4):
    row = []
    for h in F:
        n = act(h,N[s])
        k = int(s==0)-P@np.array(n,dtype=np.int16)
        asc = (k>0)|((k==0)&positive(n))
        row.append((ix[mul(h,S[s])],int(dot(act(h,B[s]),stride)),pack(asc)))
    trans.append(row)

@lru_cache(None)
def word(p,h):
    if (p,h)==(O,E):
        return ()
    for s in range(4):
        n = act(h,N[s])
        k = int(s==0)-dot(p,n)
        if k<0 or (k==0 and not positive(n)):
            return word(add(p,act(h,B[s])),mul(h,S[s]))+(s,)
    raise AssertionError((p,h))

def product(w):
    p,h = O,E
    for s in w:
        p,h = add(p,act(h,B[s])),mul(h,S[s])
    return p,h

def ideal(w, reduced=True):
    rows = [0]*48
    rows[h1] = 1<<int(addr[pi[O]])
    for s in w:
        out = rows.copy()                     # skip this top letter
        for b,(j,d,asc) in zip(rows,trans[s]):
            b &= asc if reduced else inside   # select this top letter
            out[j] |= (b<<d) if d>=0 else (b>>-d)
        rows = out
    assert all((b & ~inside)==0 for b in rows), "translation cube was too small"
    return rows

# Regular top language for dominant translations: U^i V^j T^k C^eps,
# followed by a finite suffix. All four translation blocks are length-additive.
blocks = [word(p,E) for p in [(-2,0,0),(-1,-1,0),(-2,-2,-2),(-2,-1,-1)]]
def dominant_word(lam,h):
    a,b,c = lam
    assert a>=b>=c>=0 and (a+b+c)%2==0
    i,j,k,eps = (a-b)//2,b-c,c//2,c%2
    w = blocks[0]*i+blocks[1]*j+blocks[2]*k+blocks[3]*eps+word(O,h)
    p = tuple(-x for x in lam)
    assert product(w)==(p,h) and len(w)==length[ix[h],pi[p]]
    return w

# On the target orientation s_alpha h, the possible reflection images have
# translations p+Z alpha^vee. 'u' increases by one per mirror-index step.
fibers = []
for r,d in zip(roots,cor):
    r,d = np.array(r,dtype=np.int16),np.array(d,dtype=np.int16)
    mat = np.eye(3,dtype=np.int16)-np.outer(d,r)
    ref = tuple(int(row[np.flatnonzero(row)[0]])*(int(np.flatnonzero(row)[0])+1)
                for row in mat)
    perm = np.array([ix[mul(ref,h)] for h in F])
    i = int(np.flatnonzero(d)[0])
    u = P[:,i]//d[i]
    _,fid = np.unique(P-u[:,None]*d,axis=0,return_inverse=True)
    fid = fid.ravel()
    order = np.lexsort((u,fid))
    fs,us = fid[order],u[order]
    assert np.all((np.diff(fs)!=0)|(np.diff(us)==1))
    first = np.r_[0,np.flatnonzero(np.diff(fs))+1]
    last = np.r_[first[1:]-1,len(P)-1]
    fibers.append((perm,fid,order,first,last,u))

def linecounts(m,f):
    _,_,o,first,last,u = f
    v = m[:,o]
    start,end = v.copy(),v.copy()
    start[:,1:] &= ~v[:,:-1]
    end[:,:-1] &= ~v[:,1:]
    start[:,first] = v[:,first]
    end[:,last] = v[:,last]
    # Disjoint integer progression [s,e] contributes (e+1)-s.
    counts = np.add.reduceat(end*(u[o]+1)-start*u[o],first,axis=1,dtype=np.int16)
    assert np.array_equal(counts,np.add.reduceat(v,first,axis=1,dtype=np.int16))
    return counts

def degrees(m):
    ans = np.zeros(m.shape,dtype=np.int16)
    for f in fibers:
        perm,fid = f[:2]
        ans += linecounts(m,f)[perm[:,None],fid]
    return ans

def sees(m):
    # All reflection rises, not just covers. Reflection-related vertices
    # are Bruhat-comparable, so comparison of lengths orients each edge.
    ans = np.zeros(length.shape,dtype=bool)
    ht = np.where(m,length,-1)
    for perm,fid,o,first,last,u in fibers:
        mx = np.maximum.reduceat(ht[:,o],first,axis=1)
        ans |= mx[perm[:,None],fid]>length
    return ans

def rise_hist(D,pos):
    h,j = np.nonzero(D)
    ph,pj = np.nonzero(pos)
    step = int(length.max())+2
    best = np.full(len(j),step,dtype=int)
    for perm,fid,*_ in fibers:
        nf = int(fid.max())+1
        key = np.sort((ph*nf+fid[pj])*step+length[ph,pj])
        g = perm[h]*nf+fid[j]
        loc = np.searchsorted(key,g*step+length[h,j]+1)
        good = loc<len(key)
        q = np.flatnonzero(good)
        if len(q):
            q = q[key[loc[q]]//step==g[q]]
            best[q] = np.minimum(best[q],key[loc[q]]%step-length[h[q],j[q]])
    assert np.all(best<step)
    vals,counts = np.unique(best,return_counts=True)
    return dict(zip(vals.tolist(),counts.tolist()))

def overlap():
    dom = [(a,b,c) for a in range(A+1) for b in range(a+1)
           for c in range(b+1) if (a+b+c)%2==0]
    js = np.array([pi[tuple(-x for x in mu)] for mu in dom])
    sorted_abs = np.sort(np.abs(P),axis=1)[:,::-1].cumsum(axis=1)
    n0 = npos = 0
    for lam in dom:
        w = dominant_word(lam,H0)
        rows = ideal(w)
        assert len(set(rows))==1
        v = unpack(rows[0])[None,:]
        assert np.array_equal(v[0],np.all(sorted_abs<=np.cumsum(lam),axis=1))
        degree = np.zeros(len(dom),dtype=int)
        for f in fibers:
            degree += linecounts(v,f)[0,f[1][js]]
        keep = v[0,js]
        q = degree[keep]-len(w)
        assert np.all(q>=0) and q[-1]==0 if lam==dom[-1] else np.all(q>=0)
        assert degree[dom.index(lam)]==len(w)
        n0 += int((q==0).sum())
        npos += int((q>0).sum())
        if lam==(2,0,0):
            print("overlap example: lambda, top length, (mu,degree)",
                  lam,len(w),[(mu,int(d)) for mu,d,k in zip(dom,degree,keep) if k])
    print("overlap parents, zero dominant pairs, positive dominant pairs:",
          len(dom),n0,npos,flush=True)
    assert (len(dom),n0,npos)==(146,897,8327)

def obj(h,j):
    return (P[j].tolist(),list(F[h]))

def neighbors(h,j,m):
    for r,(perm,fid,o,first,last,u) in enumerate(fibers):
        t = int(perm[h])
        for z in np.flatnonzero(m[t] & (fid==fid[j])):
            k = int(R[r]@P[j]+u[z]-u[j])
            yield r,k,t,int(z)

def test(w):
    p,h = product(w)
    rows = ideal(w)
    m = np.stack([unpack(b) for b in rows])
    deg = degrees(m)
    L = len(w)
    assert length[ix[h],pi[p]]==deg[ix[h],pi[p]]==L and np.all(deg[m]>=L)
    pos = m & (deg>L)
    D = m & ~pos & sees(pos)
    U = m & ~(pos|D)
    bad = U & sees(D)
    out = dict(top=[p,h],word=''.join(map(str,w)),L=L,size=int(m.sum()),
               positive=int(pos.sum()),undetected=int(U.sum()),rise=rise_hist(D,pos))
    if bad.any():
        i,j = map(int,np.argwhere(bad)[0])
        _,_,a,b = next(t for t in neighbors(i,j,m)
                       if D[t[2],t[3]] and length[t[2],t[3]]>length[i,j])
        _,_,c,d = next(t for t in neighbors(a,b,m)
                       if pos[t[2],t[3]] and length[t[2],t[3]]>length[a,b])
        # Replay with *unfiltered* subwords, then count each neighbor's
        # complete fiber explicitly instead of using progression endpoints.
        assert rows==ideal(w,False)
        for (lo,lj),(hi,hj) in [((i,j),(a,b)),((a,b),(c,d))]:
            rr = ideal(word(tuple(P[hj].tolist()),F[hi]),False)
            assert (rr[lo]>>int(addr[lj]))&1
        def recount(v,jj):
            n = sum(1 for _ in neighbors(v,jj,m))
            assert n==deg[v,jj]
            return n
        out.update(x=obj(i,j),via=obj(a,b),z=obj(c,d),dx=recount(i,j),dz=recount(c,d),
                   upward=[(roots[r],k,obj(t,z),int(length[t,z]),recount(t,z))
                           for r,k,t,z in neighbors(i,j,m) if length[t,z]>length[i,j]])
        print("MODEL",json.dumps(out),flush=True)
        return True
    # Checkable UNSAT certificate: give generators g for the finite union
    # of principal ideals equal EXACTLY to P union D. Its complement U
    # is then upward closed and contains no positive vertex.
    K = pos|D
    gen = np.argwhere(K & ~sees(K))
    union = [0]*48
    for i,j in gen:
        assert pos[i,j]
        small = ideal(word(tuple(P[j].tolist()),F[i]))
        union = [a|b for a,b in zip(union,small)]
    assert np.array_equal(np.stack([unpack(b) for b in union]),K)
    out['ideal_generators'] = [obj(i,j) for i,j in gen]
    print("CERT",json.dumps(out,separators=(',',':')),flush=True)
    return False

if __name__=='__main__':
    overlap()
    # Fix a regular lambda. These tops have length H-2, hence odd;
    # every spherical coatom has even length, even for a different parent.
    lam = (8,4,2)
    p = tuple(-x for x in lam)
    tops = {}
    for i in (1,2,3):
        for j in (1,2,3):
            if i!=j:
                h = mul(mul(H0,S[i]),S[j])
                tops[p,h] = dominant_word(lam,h)
            pp,h = act(S[i],p),mul(mul(S[i],H0),S[j])
            tops[pp,h] = word(pp,h)
    assert len(tops)==14
    for w in tops.values():
        assert len(w)==len(dominant_word(lam,H0))-2
        if test(w):
            break
'''
path = pathlib.Path(tempfile.mkdtemp(prefix="lookup-b3-")) / "automaton.py"
path.write_text(source, encoding="ascii")
print("retained replay source:", path, hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)
runpy.run_path(str(path), run_name="__main__")
```
