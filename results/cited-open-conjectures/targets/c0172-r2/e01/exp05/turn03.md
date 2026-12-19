```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

def edge(u,v): return (min(u,v),max(u,v))

def triangle(t): return set(combinations(sorted(t),2))

def triang(p):
    if len(p)<3:
        yield ()
    else:
        for i in range(1,len(p)-1):
            for l in triang(p[:i+1]):
                for r in triang(p[i:]):
                    yield ((p[0],p[i],p[-1]),)+l+r

def canon(P,E):
    priv={u for e in E for u in e}-{0,*P}
    g={}
    for v in priv:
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
        outer=list(map(lambda e:edge(*e),zip(arc,arc[1:])))
        p=tuple(dict.fromkeys((1,*arc,3)))
        opts=list(triang(p))
        if len(p)>=4: opts.append(tuple((6,p[i-1],p[i]) for i in range(len(p))))
        for j,ann in enumerate(opts):
            faces=((0,1,3),)+ann
            base=set.union(*(triangle(t) for t in faces))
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
                                E1.update(triangle((20,21,22)))
                                E1.update(edge(20+x,t[y]) for x in range(3) for y in range(3) if x!=y)
                        for em in range(1<<len(outer)):
                            if notch>=0 and em>>notch&1 or k+em.bit_count()>5: continue
                            E=E1.copy()
                            for i,e in enumerate(outer):
                                if em>>i&1: E.update(edge(30+i,v) for v in e)
                            out.setdefault(canon(P,E),(L,R,w,j,notch,octi,gm,em))
    return out

# Color the hub 0 and consecutive inner ports 1,2,3 periodically.
# A split inner port always has both inner edges, so sees 0 and the other
# two inner colors. At the outermost vertex of each rung (also at merged
# rungs) the contributions have exactly one common neighbor: inner or hub.
# This leaves one exact seam check per rung, without assuming properness.
pc=np.array([v.bit_count() for v in range(16)],dtype=np.uint8)
rot=(0,3,1,2)   # translate a right endpoint into the next letter's frame
rotmask=[sum(1<<rot[i] for i in range(4) if m>>i&1) for m in range(16)]

@lru_cache(None)
def digits(k):
    z=np.arange(4**k,dtype=np.uint32)
    return [(1<<((z>>(2*j))&3)).astype(np.uint8)[None,:] for j in range(k)]

@lru_cache(None)
def contexts(c):
    return [(d,m) for d in range(3) for m in range(16)
            if m>>c&1 and (d==2 or m.bit_count()<=1+d)]

@lru_cache(None)
def accept(c,d,m):
    return sum(1<<j for j,(f,t) in enumerate(contexts(c))
               if (m|t).bit_count()>=min(3,1+d+f))

@lru_cache(None)
def rect(l,r):
    return sum(r<<(13*k) for k in range(13) if l>>k&1)

def evaluate(s):
    P,E=s
    a,A,b,B=P
    ls=A!=a; rs=B!=b
    assert edge(a,b) in E or not (ls or rs)
    priv=sorted({u for e in E for u in e}-{0,*P})
    N={u:set() for u in {0,*P,*priv}}
    for u,v in E: N[u].add(v); N[v].add(u)
    dl=min(2,len(N[A])-1); dr=min(2,len(N[B])-1)
    pairs=list(product(range(4) if ls else (1,),range(4) if rs else (2,)))
    cs={0:np.uint8(1),a:np.uint8(2),b:np.uint8(4)}
    if ls: cs[A]=(1<<np.array([x for x,y in pairs],np.uint8))[:,None]
    if rs: cs[B]=(1<<np.array([y for x,y in pairs],np.uint8))[:,None]
    cs.update(zip(priv,digits(len(priv))))
    def mask(u):
        z=np.uint8(0)
        for v in N[u]: z=z|cs[v]
        return z
    shape=(len(pairs),4**len(priv))
    ok=np.ones(shape,dtype=bool)
    for u in priv: ok &= pc[mask(u)]>=min(3,len(N[u]))
    both=np.broadcast_to((mask(A).astype(np.uint16)<<4)|mask(B),shape)
    rows=[]; sig=0
    for j,(x,y) in enumerate(pairs):
        rel=0
        for z in np.unique(both[j,ok[j]]).tolist():
            l,r=divmod(z,16)
            rows.append((x,rot[y],dl,l,dr,rotmask[r]))
            rel |= rect(accept(1 if ls else 0,dl,l),accept(2 if rs else 0,dr,r))
        sig |= rel<<(169*j)
    return sig,rows

A=letters()
assert len(A)==1555 and len(contexts(0))==13
parts={}
reps={}
for s,desc in A.items():
    sig,rows=evaluate(s)
    k=desc[:2]
    h=parts.setdefault(k,Counter())
    if not h[sig]: reps[k,sig]=(desc,rows)
    h[sig]+=1

# X can replace H in any successful precolored word if H's set of
# jointly accepted external contexts is a subset of X's for each tuple
# of port colors. Replace one letter at a time; this does not change
# other letters' private assignments or the hub's three guaranteed colors.
mins={}
for k,h in sorted(parts.items()):
    m=[]
    for z in sorted(h,key=int.bit_count):
        if not any((t&z)==t for t in m): m.append(z)
    mins[k]=m
    print("contractions",k,"letters",sum(h.values()),"distinct signatures",len(h),
          "minimal",len(m),"zero signature",0 in h,flush=True)

# State at an incoming rung: its outermost color, previous extra degree
# (capped at two), and the previous sector's actual incident color mask.
states=[(x,d,t) for x in range(4) for d in range(3) for t in range(1,16)]
ix={z:i for i,z in enumerate(states)}
def transfer(rows):
    M=[0]*len(states)
    for x,y,dl,l,dr,r in rows:
        bit=1<<ix[y,dr,r]
        for f in range(3):
            for t in range(1,16):
                if (l|t).bit_count()>=min(3,1+dl+f):
                    M[ix[x,f,t]] |= bit
    return tuple(M)

def walk(m,M):
    out=0
    while m:
        b=m&-m; out|=M[b.bit_length()-1]; m^=b
    return out

def closes(T):
    M,*rest=T
    for i,m in enumerate(M):
        if m:
            for R in rest:
                m=walk(m,R)
                if not m: break
            if (m>>i)&1: return True
    return False

ids={}; mat=[]; ds=[]
for k,ss in mins.items():
    ids[k]=[]
    for z in ss:
        desc,rows=reps[k,z]; ids[k].append(len(mat))
        mat.append(transfer(rows)); ds.append(desc)
tested=Counter(); fails=Counter(); examples=[]
for L,R,U in product(range(2),repeat=3):
    ks=(L,R,U)
    for i,j,k in product(ids[L,R],ids[R,U],ids[U,L]):
        if (i,j,k)!=min((i,j,k),(j,k,i),(k,i,j)): continue
        tested[sum(ks)]+=1
        if not closes((mat[i],mat[j],mat[k])):
            fails[sum(ks)]+=1
            if len(examples)<12: examples.append((ds[i],ds[j],ds[k]))
print("minimal triples up to rotation tested / failed",sorted(tested.items()),sorted(fails.items()))
print("ordered compatible raw triples",sum(sum(parts[i,j].values())*sum(parts[j,k].values())*sum(parts[k,i].values()) for i,j,k in product(range(2),repeat=3)))
print("failed precoloring examples (not UNSAT certificates):",examples)
print("minimal descriptors:",ds if len(ds)<=60 else ds[:20])
```
