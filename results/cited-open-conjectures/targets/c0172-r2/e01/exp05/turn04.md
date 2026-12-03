```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import numpy as np
import time

def edge(u,v): return (min(u,v),max(u,v))
def tri(t): return set(combinations(sorted(t),2))
def triang(p):
    if len(p)<3:
        yield ()
    else:
        for i in range(1,len(p)-1):
            for l in triang(p[:i+1]):
                for r in triang(p[i:]):
                    yield ((p[0],p[i],p[-1]),)+l+r

def canon(P,E):
    g={}
    for v in {u for e in E for u in e}-{0,*P}:
        k=(tuple(edge(v,u) in E for u in (0,*P)),sum(v in e for e in E))
        g.setdefault(k,[]).append(v)
    best=None
    for blocks in product(*(permutations(g[k]) for k in sorted(g))):
        m={u:i+5 for i,u in enumerate(sum(blocks,()))}
        key=tuple(sorted(edge(m.get(u,u),m.get(v,v)) for u,v in E))
        if best is None or key<best: best=key
    return P,best

def letters():
    out={}
    for L,R,w in product(range(2),repeat=3):
        A=1 if L else 2
        B=3 if R else 4
        P=(1,A,3,B)
        arc=(A,5,B) if w else (A,B)
        outer=[edge(*e) for e in zip(arc,arc[1:])]
        p=tuple(dict.fromkeys((1,*arc,3)))
        opts=list(triang(p))
        if len(p)>=4: opts.append(tuple((6,p[i-1],p[i]) for i in range(len(p))))
        for j,ann in enumerate(opts):
            faces=((0,1,3),)+ann
            base=set.union(*(tri(t) for t in faces))
            for notch in [-1,*range(len(outer))]:
                F=list(faces); E0=base.copy()
                if notch>=0:
                    e=outer[notch]
                    (t,)=[t for t in F if set(e)<=set(t)]
                    F.remove(t); E0.remove(e)
                for octi in [-1,*range(len(F))]:
                    for gm in range(1<<len(F)):
                        if octi>=0 and gm>>octi&1: continue
                        k=w+int(any(6 in t for t in faces))+3*(octi>=0)+gm.bit_count()
                        if k>5: continue
                        E1=E0.copy()
                        for i,t in enumerate(F):
                            if gm>>i&1: E1.update(edge(10+i,v) for v in t)
                            if i==octi:
                                E1.update(tri((20,21,22)))
                                E1.update(edge(20+x,t[y]) for x in range(3) for y in range(3) if x!=y)
                        for em in range(1<<len(outer)):
                            if notch>=0 and em>>notch&1 or k+em.bit_count()>5: continue
                            E=E1.copy()
                            for i,e in enumerate(outer):
                                if em>>i&1: E.update(edge(30+i,v) for v in e)
                            out.setdefault(canon(P,E),(L,R,w,j,notch,octi,gm,em))
    return out

pc=np.array([v.bit_count() for v in range(16)],dtype=np.uint8)
@lru_cache(None)
def digits(k):
    z=np.arange(4**k,dtype=np.uint32)
    return [(1<<((z>>(2*j))&3)).astype(np.uint8)[None,:] for j in range(k)]

# External context at an outermost rung vertex: its color, number of
# nonshared neighbors capped at two, and their colors INCLUDING the
# one common neighbor. Both ends are represented with inner color 1.
C={}
I={}
OK={}
for k in range(2):
    C[k]=[(x,d,m) for x in ((1,) if k else range(4)) for d in range(3)
          for m in range(16) if m&(1 if k else 2) and (d==2 or m.bit_count()<=1+d)]
    I[k]={t:i for i,t in enumerate(C[k])}
    OK[k]=[sum(1<<i for i,(y,f,t) in enumerate(C[k]) if x==y and
               (m|t).bit_count()>=min(3,1+d+f)) for x,d,m in C[k]]

def literal(s,bcolor):
    P,E=s
    a,A,b,B=P
    L=int(a==A); R=int(b==B)
    N={v:set() for v in {0,*P}|{u for e in E for u in e}}
    for u,v in E: N[u].add(v); N[v].add(u)
    private=sorted(N.keys()-{0,*P})
    pairs=list(product((1,) if L else range(4),(bcolor,) if R else range(4)))
    cs={0:np.uint8(1),a:np.uint8(2),b:np.uint8(1<<bcolor)}
    if not L: cs[A]=(1<<np.array([x for x,y in pairs],np.uint8))[:,None]
    if not R: cs[B]=(1<<np.array([y for x,y in pairs],np.uint8))[:,None]
    cs.update(zip(private,digits(len(private))))
    def mask(u):
        z=np.uint8(0)
        for v in N[u]: z=z|cs[v]
        return z
    shape=(len(pairs),4**len(private))
    valid=np.ones(shape,dtype=bool)
    for u in private: valid &= pc[mask(u)]>=min(3,len(N[u]))
    # Outside the anchor, normal steps cycle 1->2->3->1. At a split
    # endpoint the outside normal sector supplies both 0 and a known
    # inner color. Do not rely on any other outside neighbor here.
    if not L:
        assert (a,b) in E
        valid &= pc[mask(a)|9]>=3
    if not R:
        assert (a,b) in E
        valid &= pc[mask(b)|1|(1<<(1+bcolor%3))]>=3
    pairmask=np.broadcast_to((mask(A).astype(np.uint16)<<4)|mask(B),shape)
    ren=(0,*(1+(i-bcolor)%3 for i in (1,2,3)))
    renmask=[sum(1<<ren[i] for i in range(4) if m>>i&1) for m in range(16)]
    dl=min(2,len(N[A])-1); dr=min(2,len(N[B])-1)
    rows=[]
    for j,(x,y) in enumerate(pairs):
        for z in np.unique(pairmask[j,valid[j]]).tolist():
            l,r=divmod(z,16)
            rows.append((I[L][x,dl,l],I[R][ren[y],dr,renmask[r]]))
    return L,R,rows

def pack(rows,w):
    return sum(r<<(i*w) for i,r in enumerate(rows))
def single(L,R,rows):
    T=[0]*len(C[L])
    for i,j in rows: T[i]|=OK[R][j]
    def apply(m):
        o=0
        while m:
            b=m&-m; o|=T[b.bit_length()-1]; m-=b
        return o
    return pack([apply(m) for m in OK[L]],len(C[R])),tuple(T)

def minimal(Z):
    out=[]
    for z in sorted(set(Z),key=int.bit_count):
        if not any((y&z)==y for y in out): out.append(z)
    return tuple(sorted(out))

A=letters()
assert len(A)==1555
types=list(product(range(2),repeat=2))
S={k:{} for k in types}
anchors={b:[] for b in (1,2,3)}
for s,desc in A.items():
    for b in (1,2,3):
        L,R,rows=literal(s,b)
        # Exact set of simultaneous right/left contexts offered by this
        # anchor. An open path closes iff its relation meets this bitset.
        anchor=sum(1<<(j*len(C[L])+i) for i,j in rows)
        anchors[b].append((L,R,anchor))
        if b==2:
            z,T=single(L,R,rows)
            S[L,R].setdefault(z,T)

M={k:minimal(S[k]) for k in types}
Ts={k:[S[k][z] for z in M[k]] for k in types}
print("minimal normal letters",[(k,len(M[k])) for k in types],flush=True)

@lru_cache(maxsize=400000)
def apply(m,T):
    o=0
    while m:
        b=m&-m; o|=T[b.bit_length()-1]; m-=b
    return o

def extend(z,L,K,R,T):
    w=len(C[K]); mask=(1<<w)-1
    out=[]
    for _ in C[L]:
        out.append(apply(z&mask,T)); z>>=w
    return pack(out,len(C[R]))

# Store only minimal open-path context relations. Inclusion is preserved
# by appending any letter. Replacing a letter by a dominating one is safe
# even inside a longer path: fix its two neighbors' actual contexts first.
def advance(M):
    return {(L,R):minimal(extend(z,L,K,R,T) for K in range(2)
                          for z in M[L,K] for T in Ts[K,R]) for L,R in types}

def assess(M,b):
    @lru_cache(None)
    def works(L,R,a):
        return all(z&a for z in M[R,L])
    return [works(*t) for t in anchors[b]]

seen={}
records={}
start=time.monotonic()
for n in range(2,32):  # n-1 ordinary letters plus the anchor
    key=tuple(M[k] for k in types)
    if key in seen:
        print("EXACT RECURRENCE: sets of minimal open-path relations at lengths",
              seen[key]-1,n-1,"are identical; later sets repeat.",flush=True)
        for b in (1,2,3):
            vals=assess(M,b)
            print("recurrent anchor endpoint color",b,"universally successful",sum(vals),
                  "by contraction",dict(Counter(A[s][:2] for s,v in zip(A,vals) if v)))
            if b!=2:
                weak=[s for s,v in zip(A,vals) if not v]
                print("nonuniversal anchors",len(weak),"examples",[A[s] for s in weak[:8]])
        break
    seen[key]=n
    vals={b:assess(M,b) for b in (1,2,3)}
    counts=[sum(vals[b]) for b in (1,2,3)]
    print("path length",n-1,"minimal counts",[len(M[k]) for k in types],
          "anchors closing EVERY such path (end inner 1/2/3)",counts,flush=True)
    records[n]=counts
    if n>=3:
        b={0:2,1:1,2:3}[n%3]
        good=Counter(A[s][:2] for s,v in zip(A,vals[b]) if v)
        total=Counter(d[:2] for d in A.values())
        whole=np.array([[total[i,j] for j in range(2)] for i in range(2)],dtype=object)
        bad=np.array([[total[i,j]-good[i,j] for j in range(2)] for i in range(2)],dtype=object)
        certified=np.trace(np.linalg.matrix_power(whole,n))-np.trace(np.linalg.matrix_power(bad,n))
        print("cyclic length",n,"ordered words certified by SOME single anchor",certified,
              "of",np.trace(np.linalg.matrix_power(whole,n)),flush=True)
    if sum(map(len,M.values()))>6000 or time.monotonic()-start>160:
        print("stopping before expensive next product",flush=True); break
    M=advance(M)
```
