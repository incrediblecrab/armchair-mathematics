```python
import os, tempfile, time, signal
work = tempfile.mkdtemp(prefix="dual-chow-")
source = r'''
from collections import Counter
from functools import lru_cache as cache
from itertools import product, combinations
from math import comb
from time import monotonic
import os, sys, pickle
import numpy as np
import sympy as sp

mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
even = 0x15555
N = 4**9
def double(v):
    a,b = v & even,(v >> 1) & even
    return b | ((a^b)<<1)
D = [double(v) for v in range(N)]
sc = (None,range(N),D,[v^D[v] for v in range(N)])
inv = (0,1,3,2)
norm = [0]+[sc[inv[v >> ((v.bit_length()-1)&~1)]][v] for v in range(1,N)]

def coords(X):
    piv = {}
    Y = []
    k = 0
    for v in X:
        z = 0
        while v:
            i = (v.bit_length()-1)&~1
            a = v >> i
            if i not in piv:
                e = 1 << (2*k)
                s = sc[inv[a]]
                piv[i] = s[v],s[z^e]
                z = e
                k += 1
                break
            u,t = piv[i]
            v ^= sc[a][u]
            z ^= sc[a][t]
        assert z
        Y.append(norm[z])
    return k, tuple(sorted(Y))

@cache(None)
def unif(k,n):
    out = []
    for t in range(1 << max(0,k-1)):
        j,v = n,1
        while t:
            i = t.bit_length()
            v *= comb(j,i)
            t ^= 1 << (i-1)
            j = i
        out.append(v)
    return tuple(out)

@cache(4096)
def coloop(k,F):
    out = []
    for t in range(1 << k):
        a = [i+1 for i in range(k) if t >> i & 1]
        z = 0
        for cut in range(len(a)+1):
            b = 0
            for j,h in enumerate(a):
                q = h-(j>=cut)
                if 0<q<k:
                    b |= 1 << (q-1)
            z += F[b]
        out.append(z)
    return tuple(out)

@cache(None)
def small_tables(k):
    V = np.arange(4**k,dtype=np.uint32)
    H = np.array([v for v in range(1,4**k) if norm[v]==v],dtype=np.uint32)
    A = np.zeros((len(V),len(H)),dtype=np.uint8)
    for i in range(k):
        a,b = (V >> (2*i)) & 3,(H >> (2*i)) & 3
        A ^= mul[a[:,None],b]
    A = np.ascontiguousarray(A==0,dtype=np.uint8)
    base = [1<<(2*i) for i in range(k)]
    ha = A[base].sum(axis=0,dtype=np.uint8)
    if k==4:
        return A,ha
    # Rank-three ambient spaces in dimension five are annihilators of
    # dual lines. Each lies in the five hyperplanes on that dual line.
    H = list(map(int,H))
    ind = {v:i for i,v in enumerate(H)}
    lines = []
    for i,u in enumerate(H):
        seen = set()
        for j in range(i+1,len(H)):
            if j in seen:
                continue
            v = H[j]
            other = [ind[norm[u^sc[a][v]]] for a in range(1,4)]
            seen.update(other)
            if min(other)>j:
                lines.append([i,j,*other])
    assert len(lines)==5797
    L = np.array(lines,dtype=np.int32)
    P = np.ascontiguousarray(A[:,L[:,0]] & A[:,L[:,1]])
    pa = P[base].sum(axis=0,dtype=np.uint8)
    return A,ha,P,pa,L

def lower2(n):
    return (1,n,comb(n,2),n*(n-1))

def plane_flags(triples,hist):
    # Three points always span a plane. Replace the binom(m,3)
    # contributions of each plane of size m>=4 by one plane.
    f = [triples*z for z in (1,3,3,6)]
    for m in np.flatnonzero(hist):
        m = int(m)
        w = int(hist[m])
        c = comb(m,3)
        for i,(a,b) in enumerate(zip(lower2(m),(1,3,3,6))):
            f[i] += w*(a-c*b)
    return tuple(f)

def small(k,Y):
    n = len(Y)
    extra = [v for v in Y if v & (v-1)]  # normalized singleton supports are units
    assert len(extra)==n-k
    tab = small_tables(k)
    def sizes(A,b):
        return b+A[extra].sum(axis=0,dtype=np.uint8)
    H = sizes(*tab[:2])
    if k==4:
        return lower2(n)+plane_flags(comb(n,3),np.bincount(H[H>=4]))
    P = sizes(*tab[2:4])
    rich = P>=4
    L,m = tab[4][rich],P[rich]
    good = H>=4
    # With >=4 points, failure to span a hyperplane means its entire
    # trace lies in a unique plane with the same trace size.
    good[L[H[L]==m[:,None]]] = False
    h = H[good].astype(np.int64)
    w = good[L].sum(axis=1,dtype=np.int64)
    hm = np.zeros(n+1,dtype=np.int64)
    np.add.at(hm,m,w)
    pairs = int((h*(h-1)).sum())//2
    triples = int((h*(h-1)*(h-2)).sum())//6
    return (lower2(n)+plane_flags(comb(n,3),np.bincount(m))
            +(len(h),int(h.sum()),pairs,2*pairs)+plane_flags(triples,hm))

def sections(k,X):
    X = np.array(X,dtype=np.uint32)
    rows = np.zeros((1,len(X)),dtype=np.uint8)
    C = Counter()
    for i in range(k):
        a = ((X >> (2*i)) & 3).astype(np.uint8)
        h = rows ^ a
        z = np.packbits(h==0,axis=1,bitorder="little")
        keys,freq = np.unique(z.view("V"+str(z.shape[1])).ravel(),return_counts=True)
        for m,w in zip(keys,freq):
            C[int.from_bytes(m.tobytes(),"little")] += int(w)
        if i+1<k:
            rows = np.concatenate((rows,h,rows^mul[2,a],rows^mul[3,a]))
    assert sum(C.values())==(4**k-1)//3
    return C

def select(X,m):
    out = []
    while m:
        b = m&-m
        out.append(X[b.bit_length()-1])
        m ^= b
    return tuple(out)

def accumulate(acc,k,X,items):
    types = Counter()
    for m,w in items:
        n = m.bit_count()
        if n<3:
            continue
        if n==3:
            key = (3,unif(3,3))
        else:
            key = solve(select(X,m))
        types[key] += w
    for (j,F),w in types.items():
        ff = F+F
        for t in range(4,len(ff)):
            acc[t] += w*ff[t]

def finish(k,n,acc):
    f = list(lower2(n))+list(acc[4:])
    for t in range(4,len(f)):
        f[t],rem = divmod(f[t],(4**(k-t.bit_length())-1)//3)
        assert not rem
    return tuple(f)

@cache(60000)
def core(k,Y):
    if k<=5:
        return small(k,Y)
    acc = [0]*(1 << (k-1))
    accumulate(acc,k,Y,sections(k,Y).items())
    return finish(k,len(Y),acc)

@cache(70000)
def solve(X):
    n = len(X)
    if n<=3:
        return n,unif(n,n)
    k,Y = coords(X)
    if n==k or k<=3:
        return k,unif(k,n)
    used = 0
    for v in Y:
        if v & (v-1):
            used |= (v | (v>>1)) & even
    keep = [i for i in range(k) if used >> (2*i) & 1]
    l = len(keep)
    if l<k:
        Z = tuple(sorted(sum(((v>>(2*i))&3) << (2*j) for j,i in enumerate(keep))
                         for v in Y if v & (used|(used<<1))))
        kk,F = solve(Z)
        assert kk==l
        for j in range(l,k):
            F = coloop(j,F)
        return k,F
    if n==k+1:
        return k,unif(k,n)
    return k,core(k,Y)

def make_case(p,s):
    pts = [(1,*A,b,a,*B) for A in product((2,3),repeat=p) for b in (1,2,3) if b not in A
           for a in (2,3) for B in product(tuple(x for x in (1,2,3) if x!=a),repeat=s)]
    n = len(pts)
    assert n==(2**p+2)*2**(s+1)
    ix = {x:i for i,x in enumerate(pts)}
    X = tuple(sum(a<<(2*i) for i,a in enumerate(x)) for x in pts)
    # Certify the cap shortcut used at ranks three, four and five.
    pointset = set(map(norm.__getitem__,X))
    for u,v in combinations(X,2):
        assert all(norm[u^sc[a][v]] not in pointset for a in (1,2,3))
    A,B = list(range(1,1+p)),list(range(p+3,p+s+3))
    ops = [('swap',i,j) for I in (A,B) for i,j in zip(I,I[1:])]
    ops += [('add',i,p+2) for i in B]+[('trans',B[0],B[1])]
    if p>=3:
        ops += [('three',*A[:3])]
    ops += [('frob',0,0)]
    tables = []
    for op,i,j,*rest in ops:
        perm = []
        for x in pts:
            y = list(x)
            if op=='frob':
                y = [(0,1,3,2)[z] for z in x]
            elif op=='swap':
                y[i],y[j] = y[j],y[i]
            elif op=='add':
                y[i] ^= y[j]
            elif op=='trans':
                y[i] ^= y[j]^y[0]
            else:
                y[i] ^= y[j]^y[rest[0]]
            perm.append(ix[tuple(y)])
        assert len(set(perm))==n
        table = []
        for start in range(0,n,8):
            row = [0]*256
            for a in range(1,256):
                t = a&-a
                j0 = start+t.bit_length()-1
                row[a] = row[a^t] | ((1<<perm[j0]) if j0<n else 0)
            table.append(row)
        tables.append(table)
    return X,tables

def orbits(C,tables):
    todo = dict(C)
    out = []
    while todo:
        m,w = todo.popitem()
        stack = [m]
        while stack:
            a = stack.pop()
            digits = a.to_bytes(len(tables[0]),"little")
            for table in tables:
                b = sum(row[d] for row,d in zip(table,digits))
                if b in todo:
                    stack.append(b)
                    w += todo.pop(b)
        out.append((m,w))
    assert sum(w for m,w in out)==sum(C.values())
    return sorted(out,key=lambda a:(a[0].bit_count(),a[0]))

def certificate(r,F):
    H = [0]*r
    for t in range(1<<(r-1)):
        rr = [0]+[i+1 for i in range(r-1) if t>>i & 1]+[r]
        a = [1]
        for lo,hi in zip(rr,rr[1:]):
            width = hi-lo+(hi!=r)
            b = [0]*(len(a)+width-1)
            for i,z in enumerate(a):
                for j in range(width):
                    b[i+j] += z
            a = b
        v = (-1)**(t.bit_count()+r+1)*F[t]
        for i,z in enumerate(a):
            H[i] += v*z
    assert H==H[::-1]
    d = (r-1)//2
    g = []
    for i in range(d+1):
        g.append(H[i]-sum(g[j]*comb(r-1-2*j,i-j) for j in range(i)))
    h = list(F[:1<<(r-1)])
    for i in range(r-1):
        for t in range(len(h)):
            if t >> i & 1:
                h[t] -= h[t^(1<<i)]
    g2 = [0]*(d+1)
    for t in range(1<<(r-2)):
        if not (t & (t<<1)):
            g2[t.bit_count()] += h[(len(h)-1)^t]
    assert g==g2
    y = sp.Symbol("y")
    Q = sp.Poly.from_list(g,y,domain=sp.QQ)
    sq = Q.sqf_part()
    zero = int(sq.eval(0)==0)
    seq = (sq.exquo(sp.Poly(y,y)) if zero else sq).sturm()
    def V(at):
        s = [(z.LC()*(-1)**z.degree() if at<0 else z.LC() if at>0 else z.eval(0)) for z in seq]
        s = [v>0 for v in s if v!=0]
        return sum(a!=b for a,b in zip(s,s[1:]))
    a,b,c = map(V,(-1,0,1))
    print("r",r,"Q descending",g,"squarefree degree",sq.degree(),"Sturm",(a,b,c),
          "distinct (-,0,+)",(a-b,zero,b-c),"isolators",Q.intervals(eps=sp.Rational(1,100)),flush=True)
    if a-b+zero!=sq.degree():
        print("candidate H ascending",H,flush=True)
    return g

def run(p,s,folder):
    start = monotonic()
    X,G = make_case(p,s)
    k = coords(X)[0]
    assert k==p+s+3
    O = orbits(sections(k,X),G)
    acc = [0]*(1<<(k-1))
    path = os.path.join(folder,"counts-%d-%d.pkl"%(p,s))
    i = 0
    if os.path.isfile(path):
        with open(path,"rb") as f:
            old,i,acc = pickle.load(f)
        assert old==O
    print("case",p,s,"columns",len(X),"rank",k,"orbits",len(O),"resume",i,flush=True)
    while i<len(O):
        j = min(len(O),i+8)
        accumulate(acc,k,X,O[i:j])
        i = j
        with open(path+".new","wb") as f:
            pickle.dump((O,i,acc),f)
        os.replace(path+".new",path)
        if i%64==0:
            print("orbit",i,"of",len(O),"seconds",round(monotonic()-start,1),flush=True)
    F = finish(k,len(X),acc)
    print("flat counts",[1]+[F[1<<i] for i in range(k-1)]+[1],flush=True)
    for r in range(7,k+1):
        g = certificate(r,F)
        if (p,s)==(2,2):
            assert g==[1109052,28496355,61707643,8971895]
    print("complete",(p,s),"seconds",round(monotonic()-start,2),flush=True)
    core.cache_clear()
    solve.cache_clear()
'''
path = os.path.join(work,"experiment.py")
with open(path,"x") as f:
    f.write(source)
print("Reproducible program and batch checkpoints:",work,flush=True)
ns = {}
exec(compile(source,path,"exec"),ns)
class TimeBudget(Exception):
    pass
def stop(*unused):
    raise TimeBudget
signal.signal(signal.SIGALRM,stop)
signal.alarm(280)
try:
    for p,s in ((2,2),(3,3),(4,2)):
        ns["run"](p,s,work)
except TimeBudget:
    print("Budget reached; last completed batch saved for",(p,s),flush=True)
finally:
    signal.alarm(0)
```
