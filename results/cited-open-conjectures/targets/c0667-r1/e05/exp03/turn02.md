```python
from pathlib import Path
import pickle
from itertools import combinations_with_replacement
from collections import Counter

work = Path("/tmp/comet_edge_2f8h_g0l")
exec((work/"edge.py").read_text())

stage2 = r'''
F = 88
Q = 1 << F
C = 36

def trim(c):
    c = list(c)
    while c[-1] == 0:
        c.pop()
    return tuple(c)

def full(p,h):
    a = [0]*(h+1)
    a[::2] = coeff(p,h)
    return a

def shiftpoly(p,d,h,sign):
    a = full(p,h)
    a[1::2] = [sign*x for x in coeff(d,h-1)]
    return trim(a)

def times(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j] += x*y
    return c

def joined(p,d,u,e,h):
    a = times(full(p,h),full(u,h))
    b = times(full(d,h-1),full(e,h-1))
    for j,x in enumerate(b):
        a[j+2] -= x
    return trim(a)

@lru_cache(maxsize=1024)
def scl(c,bits):
    return tuple(v << (j*bits) for j,v in enumerate(c))

def above(c,m,bits):
    # Descartes is exact for real-rooted polynomials. Zeros at m are excluded.
    b = list(scl(c,bits))
    signs = []
    while len(b)>1:
        for i in range(1,len(b)):
            b[i] += m*b[i-1]
        z = b.pop()
        if z:
            signs.append(z>0)
    signs.append(True)
    return sum(i!=j for i,j in zip(signs,signs[1:]))

def isolate(c,v,rank):
    seed = int(v*(1<<C))
    pad = 2
    while True:
        a,b = seed-pad,seed+pad
        na,nb = above(c,a,C),above(c,b,C)
        if na >= rank > nb:
            break
        pad *= 2
        assert pad < (1<<C)
    assert a>0  # trim removes only zero eigenvalues
    a <<= F-C
    b <<= F-C
    cc = scl(c,F)
    single = na==rank and nb==rank-1 and ev(cc,a)!=0 and ev(cc,b)!=0
    while b-a>1:
        m = (a+b)//2
        if single:
            z = ev(cc,m)
            if z==0:
                return (m,m)
            below = (z<0) == bool(rank%2)
        else:
            below = above(c,m,F)>=rank
        if below:
            a = m
        else:
            b = m
    return (a,b)

def diff(u,l):
    return (u[0]-l[1],u[1]-l[0])

def exhibit(box,bits=72):
    s = 1 << (F-bits)
    return (box[0]//s,-(-box[1]//s))

def ratio(box,win):
    return (10**6*box[0]//win[1],-(-10**6*box[1]//win[0]))

def rootcode(g,v=0,parent=-1):
    c = 1
    for z in sorted(rootcode(g,u,v) for u in g[v] if u!=parent):
        c = (c << z.bit_length()) | z
    return c<<1

def cometroot(h,k):
    g = nx.path_graph(h-k)
    g.add_edges_from((h-k-1,i) for i in range(h-k,h))
    return rootcode(g)

@lru_cache(maxsize=512)
def matrix(rc):
    g = decode(rc)
    return nx.to_numpy_array(g,nodelist=list(range(len(g))))

def channels(rc,p,d,h):
    a = matrix(rc).copy()
    a[0,0] = -1
    l = isolate(shiftpoly(p,d,h,1),np.linalg.eigvalsh(a)[-1],1)
    a[0,0] = 1
    u = isolate(shiftpoly(p,d,h,-1),np.linalg.eigvalsh(a)[-1],1)
    return l,u

def direct(rc,sc,pr,sr,h):
    a = np.zeros((2*h,2*h))
    a[:h,:h],a[h:,h:] = matrix(rc),matrix(sc)
    a[0,h] = a[h,0] = 1
    vals = np.linalg.eigvalsh(a)
    c = joined(*pr,*sr,h)
    return diff(isolate(c,vals[-1],1),isolate(c,vals[-2],2))

def run2(h):
    M,retained = pickle.loads((work/f"h{h}.pkl").read_bytes())
    ck = {k:cometroot(h,k) for k in range(h)}
    comet = set(ck.values())
    gaps = {}
    for rc in comet:
        p,ds = forms(decode(rc))
        l,u = channels(rc,p,ds[rc],h)
        gaps[rc] = diff(u,l)
    best = min(comet,key=lambda x:gaps[x][0])
    G = gaps[best]
    assert G[1]*M <= Q and all(G[1]<gaps[x][0] for x in comet-{best})
    print("n",2*h,"winning k",[k for k in ck if ck[k]==best],
          "2^72 G",exhibit(G),"runner-up k",
          min((k for k in ck if ck[k]!=best),key=lambda k:gaps[ck[k]][0]),flush=True)
    stats = Counter()
    near = []
    for m,trees,dirty,r in retained:
        dirty = set(dirty)
        props = {}
        for tc in trees:
            p,ds = forms(decode(tc))
            for rc,d in ds.items():
                assert rc not in props
                props[rc] = (p,d)
        assert len(props)==r and dirty<=props.keys()
        iv = {rc:channels(rc,*pr,h) for rc,pr in props.items()}
        for rc in dirty:
            l,u = iv[rc]
            box = diff(u,l)
            if rc==best:
                assert box==G
                stats["winning doubles"] += 1
            elif box[0]>G[1]:
                stats["exceptional doubled losses"] += 1
            else:
                print("UNRESOLVED OR WINNING DOUBLE",h,rc,exhibit(box),flush=True)
            if box[0] <= 8*G[1]:
                near.append((box,rc,rc))
        for rc,sc in combinations_with_replacement(props,2):
            if rc==sc or not (rc in dirty or sc in dirty):
                continue
            l,u = iv[rc]
            t,v = iv[sc]
            low = min(u[0],v[0])-max(l[1],t[1])
            nested = ((l[1]<=t[0] and v[1]<=u[0]) or
                      (t[1]<=l[0] and u[1]<=v[0]))
            stats["mixed stage 2"] += 1
            if nested:
                stats["certifiably nested"] += 1
            if low<=G[1]:
                stats["mixed overlap not strictly above G"] += 1
                stats["of these certifiably nested"] += int(nested)
            if low>8*G[1]:
                continue
            box = direct(rc,sc,props[rc],props[sc],h)
            stats["mixed joined-polynomial checks at 8G"] += 1
            assert box[1]>=low
            if box[0] <= G[1]:
                print("UNRESOLVED OR WINNING MIXED",h,rc,sc,exhibit(box),flush=True)
            if box[0] <= 8*G[1]:
                near.append((box,rc,sc))
    assert stats["winning doubles"]==1
    print("counts",dict(stats),flush=True)
    # Good-good omitted pairs have overlap > 8/M >= 8G.
    for name,pred in (("noncomet",lambda a,b:a!=b or a not in comet),
                      ("mixed",lambda a,b:a!=b)):
        seq = sorted(x for x in near if pred(x[1],x[2]))
        if not seq:
            print(name,"all strictly above 8G",flush=True)
            continue
        box,a,b = seq[0]
        closest = [x for x in seq if x[0][0]<=box[1]]
        print(name,"count within 8G",len(seq),"minimum ratio times 10^6",
              ratio(box,G),"2^72 gap",exhibit(box),"codes",a,b,
              "unseparated minimum records",len(closest),flush=True)
        for rc in sorted({a,b}):
            print("root 0, edges",sorted(decode(rc).edges()),flush=True)
    return G,ck,stats,near
'''
(work/"stage2.py").write_text(stage2)
exec(stage2)
for h in (15,16,17,18):
    ans = run2(h)
    (work/f"s{h}.pkl").write_bytes(pickle.dumps(ans))
```
