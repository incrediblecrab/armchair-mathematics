```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import prod
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start = monotonic()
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

@lru_cache(None)
def neighborhoods(s):
    P,E=s
    N={u:set() for u in {0,*P}|{u for e in E for u in e}}
    for u,v in E: N[u].add(v); N[v].add(u)
    return N,tuple(sorted(N.keys()-{0,*P}))

pc=np.array([v.bit_count() for v in range(16)],np.uint8)
@lru_cache(None)
def digits(k):
    z=np.arange(4**k,dtype=np.uint32)
    return [(1<<((z>>(2*j))&3)).astype(np.uint8)[None,:] for j in range(k)]

def private_choices(s,cols):
    P,E=s
    N,priv=neighborhoods(s)
    c={0:np.uint8(1),**dict(zip(priv,digits(len(priv))))}
    for i,u in enumerate(P):
        c[u]=(1<<np.array([t[i] for t in cols],np.uint8))[:,None]
    def mask(u):
        z=np.uint8(0)
        for v in N[u]: z=z|c[v]
        return z
    ok=np.ones((len(cols),4**len(priv)),dtype=bool)
    for u in priv: ok &= pc[mask(u)]>=min(3,len(N[u]))
    return ok,mask

C={}; I={}; K={}
for contracted in (0,1):
    C[contracted]=[(x,d,m) for x in ((1,) if contracted else range(4)) for d in range(3)
                   for m in range(16) if m&(1 if contracted else 2) and
                   (d==2 or m.bit_count()<=1+d)]
    I[contracted]={t:i for i,t in enumerate(C[contracted])}
    K[contracted]=tuple(sum(1<<i for i,(y,f,t) in enumerate(C[contracted])
                            if x==y and (m|t).bit_count()>=min(3,1+d+f))
                        for x,d,m in C[contracted])

def offered(s,b):
    # Hub 0, left inner 1, right inner b. Renormalize the right frame.
    P,E=s; a,A,h,B=P; L=int(a==A); R=int(h==B)
    N,_=neighborhoods(s)
    assert (L and R) or (a,h) in E
    cols=list(product((1,),(1,) if L else range(4),(b,),(b,) if R else range(4)))
    ok,mask=private_choices(s,cols)
    both=np.broadcast_to((mask(A).astype(np.uint16)<<4)|mask(B),ok.shape)
    dl=min(2,len(N[A])-1); dr=min(2,len(N[B])-1)
    ren=(0,*(1+(i-b)%3 for i in (1,2,3)))
    rt=[sum(1<<ren[i] for i in range(4) if m>>i&1) for m in range(16)]
    O=[0]*len(C[L])
    for j,(_,x,_,y) in enumerate(cols):
        for z in np.unique(both[j,ok[j]]).tolist():
            l,r=divmod(z,16)
            O[I[L][x,dl,l]] |= 1<<I[R][ren[y],dr,rt[r]]
    return tuple(O)

def mul(A,B):
    memo={0:0}; out=[]
    for row in A:
        if row not in memo:
            m=row; z=0
            while m:
                t=m&-m; z|=B[t.bit_length()-1]; m-=t
            memo[row]=z
        out.append(memo[row])
    return tuple(out)

def tr(A,w):
    out=[0]*w
    for i,m in enumerate(A):
        while m:
            t=m&-m; out[t.bit_length()-1] |= 1<<i; m-=t
    return tuple(out)

def pack(A,w): return sum(x<<(i*w) for i,x in enumerate(A))

D=letters()
assert len(D)==1555
types=list(product(range(2),repeat=2))
classes={k:{} for k in types}
weights={k:Counter() for k in types}
for s,desc in D.items():
    L,R=k=desc[:2]
    # Simultaneous dominance for equal AND unequal inner colors. Minus-one
    # steps follow from plus-one steps by interchanging palette labels 2,3.
    sig=tuple(pack(mul(mul(K[L],offered(s,b)),K[R]),len(C[R])) for b in (1,2))
    classes[k].setdefault(sig,s); weights[k][sig]+=1

rep=[]; wt=[]; ty=[]; ids={}
for k in types:
    keep=[]
    ids[k]=[]
    for z in sorted(classes[k],key=lambda t:sum(v.bit_count() for v in t)):
        i=next((i for h,i in keep if h[0]&z[0]==h[0] and h[1]&z[1]==h[1]),None)
        if i is None:
            i=len(rep); keep.append((z,i)); ids[k].append(i)
            rep.append(classes[k][z]); ty.append(k); wt.append(0)
        wt[i]+=weights[k][z]
    print("ports",k,"paired signatures",len(classes[k]),"joint minima",len(keep),flush=True)

# For an inner coloring using 1,2,3, the hub has a certified rainbow triple.
# A split inner sees 0, both neighboring inner colors, AND its outer color.
# If the neighboring inner colors coincide, gate the outer color at this
# seam to avoid 0 and that common color. Contracted rungs use the exact test.
# This gate depends only on the shared outer color, so dominance is preserved.
O={}; KO={}; KT={}; YT={}
for i,s in enumerate(rep):
    L,R=ty[i]
    for b in (1,2,3):
        raw=offered(s,b)
        for gate in (0,1):
            q=6*i+(b-1)+3*gate
            O[q]=tuple(0 if gate and not L and x in (0,b) else row
                       for (x,d,m),row in zip(C[L],raw))
            KO[q]=mul(K[L],O[q])
            KT[q]=tr(KO[q],len(C[R]))
            YT[q]=tr(mul(KO[q],K[R]),len(C[R]))

@lru_cache(None)
def off2(a,b): return pack(mul(O[a],KO[b]),len(C[ty[b//6][1]]))
@lru_cache(None)
def acc2(a,b): return pack(mul(YT[b],KT[a]),len(C[ty[a//6][0]]))
@lru_cache(maxsize=60000)
def acc3(a,b,c): return pack(mul(mul(YT[c],KT[b]),KT[a]),len(C[ty[a//6][0]]))

def patterns(n):
    out=[]
    for p in product((1,2,3),repeat=n):
        if tuple(dict.fromkeys(p))!=(1,2,3): continue
        out.append(tuple((p[(j+1)%n]-p[j])%3+3*(p[j-1]==p[(j+1)%n]) for j in range(n)))
    return sorted(out,key=lambda t:sum(v>=3 for v in t))

def score(w,pats,first=False):
    base=tuple(6*i for i in w)
    num=0
    for p in pats:
        q=tuple(map(int.__add__,base,p))
        if off2(*q[:2]) & (acc2(*q[2:]) if len(w)==4 else acc3(*q[2:])):
            num+=1
            if first: break
    return num

def rotations(w): return {w[j:]+w[:j] for j in range(len(w))}
def shortwords(n):
    for k in product(range(2),repeat=n):
        for w in product(*(ids[k[i],k[(i+1)%n]] for i in range(n))):
            if w==min(rotations(w)): yield w

def sparse5():
    # Exactly the five-letter rotation classes using <=3 distinct representatives.
    for p in product(range(3),repeat=5):
        d=len(set(p))
        if tuple(dict.fromkeys(p))!=tuple(range(d)): continue
        for labels in permutations(range(len(rep)),d):
            w=tuple(labels[j] for j in p)
            if all(ty[w[i-1]][1]==ty[w[i]][0] for i in range(5)) and w==min(rotations(w)):
                yield w

def scan(n,words,deadline,first):
    pats=patterns(n); hist=Counter(); weighted=Counter(); sample=defaultdict(list)
    complete=True
    for j,w in enumerate(words):
        if not (j%256) and monotonic()>deadline:
            complete=False; break
        v=score(w,pats,first)
        hist[v]+=1
        weighted[v]+=len(rotations(w))*prod(wt[i] for i in w)
        if len(sample[v])<24: sample[v].append(w)
    print("length",n,"complete",complete,"inner patterns",len(pats),
          "rotation classes by score",sorted(hist.items()),
          "ordered original words by score",sorted(weighted.items()),flush=True)
    return [w for v in sorted(sample) for w in sample[v]][:24]

hard4=scan(4,shortwords(4),start+140,False)

# Unrestricted global checks on the least successful words, including ones
# for which a prescribed rainbow pattern might have failed. Find exact
# maximum hub diversity at EVERY first-rung coloring modulo hub-fixing symmetry.
def globalgraph(w):
    n=len(w); maps=[]; adj=[set()]
    def new():
        adj.append(set()); return len(adj)-1
    rungs=[]
    for i in w:
        a=new(); rungs.append((a,a if ty[i][0] else new()))
    for j,i in enumerate(w):
        s=rep[i]; P,E=s
        m={0:0,**dict(zip(P,rungs[j]+rungs[(j+1)%n]))}
        for u in neighborhoods(s)[1]: m[u]=new()
        for u,v in E:
            a,b=m[u],m[v]; adj[a].add(b); adj[b].add(a)
        maps.append(m)
    return adj,maps,rungs

@lru_cache(maxsize=16000)
def private_rows(s,colors):
    P,E=s
    ok,mask=private_choices(s,[colors])
    z=np.zeros(ok.shape,np.uint32)
    for j,u in enumerate((*P,0)): z |= mask(u).astype(np.uint32)<<(4*j)
    return np.unique(z[ok])

def verify_path(w,adj,maps,col,goal):
    path={0}; left=[]; right=[]
    for i,m in zip(w,maps):
        s=rep[i]; P,E=s; N,_=neighborhoods(s)
        colors=tuple(col[m[u]] for u in P)
        masks=[sum(1<<c for c in {col[m[v]] for v in N[u]}) for u in P]
        condition=sum(t<<(4*j) for j,t in enumerate(masks))
        rows=private_rows(s,colors)
        hs=(rows[(rows&65535)==condition]>>16).tolist()
        assert hs
        path={x|y for x in path for y in hs}
        left.append(masks[:2]); right.append(masks[2:])
    for j,m in enumerate(maps):
        for k,u in enumerate(rep[w[j]][0][:2]):
            mask=left[j][k]|right[j-1][k]
            assert mask.bit_count()>=min(3,len(adj[m[u]]))
            assert mask==sum(1<<c for c in {col[v] for v in adj[m[u]]})
    assert any(h.bit_count()>=goal for h in path)

def diagnose(ws):
    hist=Counter(); free=Counter()
    for w in ws:
        adj,maps,rungs=globalgraph(w)
        def x(v,c): return 1+4*v+c
        cl=[[x(0,0)]]
        for v,N in enumerate(adj):
            vs=[x(v,c) for c in range(4)]
            cl.append(vs); cl.extend([-a,-b] for a,b in combinations(vs,2))
            if v:
                for Q in combinations(range(4),5-min(3,len(N))):
                    cl.append([x(u,c) for u in N for c in Q])
        g={t:4*len(adj)+t for t in (1,2,3,4)}
        for t in g:
            for Q in combinations(range(4),5-t):
                cl.append([-g[t]]+[x(u,c) for u in adj[0] for c in Q])
        a,b=rungs[0]
        cs=[(0,0),(1,1)] if a==b else [(0,0),(0,1),(1,0),(1,1),(1,2)]
        best=-1
        with Solver(name='g3',bootstrap_with=cl) as sol:
            for u,v in cs:
                pin=[x(a,u),x(b,v)]
                mx=-1
                for t in (4,3,2,1,0):
                    if sol.solve(assumptions=pin+([g[t]] if t else [])):
                        pos={z for z in sol.get_model() if z>0}
                        col=[next(c for c in range(4) if x(j,c) in pos) for j in range(len(adj))]
                        verify_path(w,adj,maps,col,t)
                        mx=t; break
                hist[mx]+=1; best=max(best,mx)
        free[best]+=1
        if best<3:
            print("UNRESTRICTED UNSAT: descriptors",[D[rep[i]] for i in w],
                  "adjacency",[sorted(N) for N in adj],"fixed-hub maximum",best,flush=True)
    print("unrestricted diagnostics on",len(ws),"words: maximum hub colors, unpinned",
          sorted(free.items()),"over first-rung precoloring orbits",sorted(hist.items()),flush=True)

diagnose(hard4)
hard5=scan(5,sparse5(),start+255,True)
diagnose(hard5)
print("descriptor of first diagnostic word at each length:",
      [[D[rep[i]] for i in w] for w in (hard4+hard5[:0])[:1]+hard5[:1]],flush=True)
```
