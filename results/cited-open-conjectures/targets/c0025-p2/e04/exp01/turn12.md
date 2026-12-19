```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import gcd
from random import Random
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

def enumerate_group(gens):
    d = len(gens[0])
    I = bytes(range(d))
    tabs = [bytes(g)+bytes(range(d,256)) for g in gens]
    els, seen = [I], {I}
    for v in els:
        for t in tabs:
            w = v.translate(t)
            if w not in seen:
                seen.add(w)
                els.append(w)
    return els

def lcm_order(g):
    from math import lcm
    left = set(range(len(g)))
    k = 1
    while left:
        j = next(iter(left))
        h = 0
        while j in left:
            left.remove(j)
            j = g[j]
            h += 1
        k = lcm(k,h)
    return k

def cycle(d, seq):
    v = list(range(d))
    for a,b in zip(seq,seq[1:]+seq[:1]):
        v[a] = b
    return bytes(v)

def alt(d):
    return [cycle(d,[0,1,j]) for j in range(2,d)]

def psl2(q):
    if q==7:
        return [bytes([(i+1)%7 for i in range(7)]+[7]),
                bytes([7]+[(-pow(i,-1,7))%7 for i in range(1,7)]+[0])]
    def m(a,b):
        z = 0
        while b:
            if b&1:
                z ^= a
            b >>= 1
            a <<= 1
            if a&8:
                a ^= 11
        return z
    return [bytes([x^1 for x in range(8)]+[8]),
            bytes([m(x,2) for x in range(8)]+[8]),
            bytes([8]+[next(y for y in range(8) if m(x,y)==1) for x in range(1,8)]+[0])]

# A generating pair, together with a few necessary word orders, detects
# every embedded copy. Spurious pairs are harmless: their subgroups and
# normalizers are still actual subgroups, not conjectural fusions.
rng = Random(125)
def pairdata(gens, expected):
    es = enumerate_group(gens)
    assert len(es)==expected
    d = len(es[0])
    opts = [g for g in es if lcm_order(g)==2]
    choices = [g for g in es if 3<=lcm_order(g)<=7]
    while True:
        a,b = rng.choice(opts),rng.choice(choices)
        if len(enumerate_group([a,b]))==expected:
            break
    words = ["ab","abb","ababb","abbb","abababb","ababbabb","ababbabbb","ababbababb"]
    def evaluate(w):
        t = es[0]
        for c in w:
            t = t.translate((a if c=="a" else b)+bytes(range(d,256)))
        return lcm_order(t)
    return expected,lcm_order(a),lcm_order(b),[(w,evaluate(w)) for w in words]

models = {h:pairdata(s,h) for h,s in [(60,alt(5)),(168,psl2(7)),(360,alt(6)),
                                       (504,psl2(8)),(2520,alt(7)),(20160,alt(8))]}

def run(name,gens,N,possible):
    els = enumerate_group(gens)
    assert len(els)==N
    d = len(els[0])
    P = np.frombuffer(b''.join(els),dtype=np.uint8).reshape(N,d)
    del els
    A = np.arange(N,dtype=np.int32)
    B, stab = [], A
    while len(stab)>1:
        j = int((P[stab]==np.arange(d)).sum(axis=0).argmin())
        B.append(j)
        stab = stab[P[stab,j]==j]
    assert d**len(B)<2**63
    coeff = d**np.arange(len(B),dtype=np.int64)
    B = np.array(B)
    keys = P[:,B]@coeff
    if d**len(B)<=12_000_000:
        lu = np.full(d**len(B),-1,dtype=np.int32)
        lu[keys] = A
        def ids(a): return lu[a@coeff]
    else:
        o = keys.argsort().astype(np.int32)
        sk = keys[o]
        def ids(a): return o[np.searchsorted(sk,a@coeff)]
    I = np.argsort(P,axis=1).astype(np.uint8)[:,B].copy()
    def conj(z,s): return ids(P[z[:,None],P[s,I[z]]])
    @lru_cache(maxsize=16)
    def allconj(s): return conj(A,s)
    def left(s,z): return ids(P[s,P[z][:,B]]) if len(z)<100 else ids(P[s,P[np.ix_(z,B)]])
    def mult(a,b): return ids(P[a[:,None],P[np.ix_(b,B)]])
    gi = [int(ids(np.array(list(g))[B])) for g in gens]
    edges = [allconj(s) for s in ()]
    for s in gi:
        si = int(ids(I[s]))
        edges.append(ids(P[np.ix_(left(s,A),P[si,B])]))
    k = len(gi)
    graph = csr_matrix((np.ones(N*k,dtype=np.uint8),np.column_stack(edges).ravel(),
                        np.arange(0,N*k+1,k,dtype=np.int32)),shape=(N,N))
    cl = connected_components(graph,directed=False)[1]
    del graph,edges
    er = np.unique(cl,return_index=True)[1]
    def powers(s):
        t,pw = s,[0]
        while t:
            pw.append(int(t))
            t = int(ids(P[t,P[s,B]]))
        return np.array(pw,dtype=np.int32)
    ordc = np.array([len(powers(s)) for s in er])
    order = ordc[cl]
    cols = []
    rcmap = np.full(len(er),-1,dtype=np.int32)
    for s in sorted(er,key=lambda s:order[s]):
        if rcmap[cl[s]]>=0:
            continue
        pw = powers(s)
        prim = pw[[i for i in range(len(pw)) if gcd(i,len(pw))==1]]
        norm = int(np.isin(allconj(s),prim).sum())
        rcmap[np.unique(cl[prim])] = len(cols)
        cols.append((int(s),len(pw),len(prim),norm))
    rc = rcmap[cl]
    def row(H):
        counts = np.bincount(rc[H],minlength=len(cols))
        ans = []
        for v,(_,_,phi,norm) in zip(counts,cols):
            m,r = divmod(int(v)*norm,len(H)*phi)
            assert not r
            ans.append(m)
        return ans
    x = []
    for i,(s,k,phi,norm) in enumerate(cols):
        m = row(powers(s))
        assert not any(m[i+1:])
        w,r = divmod(N-sum(z*t for z,t in zip(x,m)),m[i])
        assert not r and w==N//norm*phi
        x.append(w)
    assert x==np.bincount(rc).tolist()

    def closure(gens,limit):
        present = np.zeros(N,dtype=bool)
        present[0] = True
        front = np.array([0],dtype=np.int32)
        total = 1
        while len(front):
            z = np.unique(np.concatenate([left(s,front) for s in gens]))
            front = z[~present[z]]
            present[front] = True
            total += len(front)
            if total>limit:
                return None
        return np.flatnonzero(present)
    def compact(H):
        cur = np.array([0],dtype=np.int32)
        gens = []
        while len(cur)<len(H):
            diff = np.setdiff1d(H,cur,assume_unique=True)
            gens.append(int(diff[np.argmax(order[diff])]))
            cur = closure(gens,len(H))
            assert cur is not None
        return gens
    def transport(gens,mask,first=False):
        z = np.flatnonzero(mask[allconj(gens[0])])
        for s in gens[1:]:
            if not len(z):
                break
            z = z[mask[conj(z,s)]]
        return bool(len(z)) if first else z
    def mask(H):
        m = np.zeros(N,dtype=bool)
        m[H] = True
        return m
    elementary, simple, normalizers = [],[],[]
    def register(H,gs,store):
        for L,_,lm in store:
            if len(L)==len(H) and transport(gs,lm,True):
                return
        hm = mask(H)
        store.append((H,gs,hm))
        normalizers.append(transport(gs,hm))
    def central(gs):
        z = np.flatnonzero(allconj(gs[0])==gs[0])
        for s in gs[1:]:
            z = z[conj(z,s)==s]
        return z
    for s,k,phi,norm in cols:
        if k>1 and all(k%i for i in range(2,int(k**0.5)+1)):
            register(powers(s),[s],elementary)
    for H,gs,hm in elementary:
        p = order[gs[0]]
        ce = central(gs)
        norm = transport(gs,hm)
        done = hm.copy()
        for t in ce[order[ce]==p]:
            if done[t]:
                continue
            done[conj(norm,t)] = True
            L = closure(gs+[t],p*len(H))
            assert L is not None and len(L)==p*len(H)
            register(L,gs+[t],elementary)

    for h in possible:
        _,oa,ob,tests = models[h]
        for a in er[ordc==oa]:
            cand = np.flatnonzero(order==ob)
            for w,target in tests:
                if not len(cand):
                    break
                v = np.zeros_like(cand)
                for c in reversed(w):
                    v = left(a,v) if c=="a" else mult(cand,v)
                cand = cand[order[v]==target]
            done = np.zeros(N,dtype=bool)
            ce = central([a])
            for b in cand:
                if done[b]:
                    continue
                done[conj(ce,b)] = True
                H = closure([a,b],h)
                if H is not None and len(H)==h:
                    assert len(central([a,b]))<60
                    register(H,[a,b],simple)

    # A maximal subgroup normalizes a minimal normal subgroup, which is
    # elementary abelian or a direct product of nonabelian simple factors.
    # No product of two factors is possible by the centralizer check.
    # Thus maximal candidates are exactly the maximal normalizers below.
    maxima,results = [],[]
    for H in sorted(normalizers,key=len,reverse=True):
        assert len(H)<N
        gs = compact(H)
        if any(transport(gs,m,True) for m in maxima):
            continue
        maxima.append(mask(H))
        marks = row(H)
        assert sum(m*w for m,w in zip(marks,x))==N
        omit = [(j,cols[j][1],w) for j,(m,w) in enumerate(zip(marks,x)) if not m]
        D = sum(w for _,_,w in omit)
        results.append((N//len(H),D))
        if 325*D<=89*N:
            print("CANDIDATE",name,"G gens",list(map(list,gens)),"H gens",P[gs].tolist(),
                  "index",marks[0],"omitted",omit,"margin",89*N-325*D,flush=True)
    print(name,"cyclic columns",len(x),"elementary abelian classes",len(elementary),
          "simple-subgroup candidate orders",sorted(len(H) for H,_,_ in simple),
          "maximal (index,D)",sorted(results),"minimum",Fraction(min(d for _,d in results),N),
          flush=True)

def unitary5():
    def add(a,b): return (a%5+b%5)%5+5*((a//5+b//5)%5)
    def m(a,b):
        x,y,u,v = a%5,a//5,b%5,b//5
        return (x*u+2*y*v)%5+5*((x*v+y*u)%5)
    def pw(a,e):
        if not a:
            return int(e==0)
        t = 1
        for _ in range(e%24):
            t = m(t,a)
        return t
    g = next(a for a in range(1,25) if pw(a,12)!=1 and pw(a,8)!=1)
    def norm(v):
        a = pw(next(x for x in v if x),-1)
        return tuple(m(a,x) for x in v)
    pts = sorted({norm((x,y,z)) for x,y,z in product(range(25),repeat=3)
                  if (x or y or z) and add(add(m(x,pw(z,5)),m(z,pw(x,5))),pw(y,6))==0})
    assert len(pts)==126
    ix = {v:i for i,v in enumerate(pts)}
    return [bytes(ix[norm(f(*v))] for v in pts) for f in
            (lambda x,y,z:(z,m(4,y),x),
             lambda x,y,z:(add(add(x,m(4,y)),m(2,z)),add(y,z),z),
             lambda x,y,z:(m(g,x),m(pw(g,4),y),m(pw(g,-5),z)))]

def linear5():
    def norm(v):
        a = pow(next(x%5 for x in v if x%5),-1,5)
        return tuple(a*x%5 for x in v)
    pts = sorted({norm(v) for v in product(range(5),repeat=3) if any(v)})
    return [bytes(pts.index(norm(f(*v))) for v in pts) for f in
            (lambda x,y,z:(y,z,x),lambda x,y,z:(x+y,y,z))]

# CFSG small-order list filtered by divisibility. PSL2(31) is excluded
# in L3(5) since a subgroup of index 25 would give a faithful action of
# a group containing 31-elements on 25 points. For A9 use the simple
# groups of minimal permutation degree <=9.
run("PSU3(5)",unitary5(),126000,[60,168,360,504,2520])
run("PSL3(5)",linear5(),372000,[60])
run("A9",alt(9),181440,[60,168,360,504,2520,20160])
```
