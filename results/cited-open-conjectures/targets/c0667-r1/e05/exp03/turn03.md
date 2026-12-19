```python
import math
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import networkx as nx
import numpy as np

W, B, F = 20, 40, 88
MASK, S, Q = (1 << W)-1, 1 << B, 1 << F

def forms(g):
    adj = [list(g[i]) for i in range(len(g))]
    @lru_cache(None)
    def msg(v, parent):
        ch = [msg(u,v) for u in adj[v] if u != parent]
        if not ch:
            return 2,1,1
        if len(ch) == 1:
            c,p,d = ch[0]
            return ((1 << c.bit_length()) | c) << 1, p+(d << W), p
        d = math.prod(p for _,p,_ in ch)
        p = d + (sum(e*(d//b) for _,b,e in ch) << W)
        c = 1
        for a,_,_ in sorted(ch):
            c = (c << a.bit_length()) | a
        return c << 1,p,d
    rows = [msg(v,-1) for v in range(len(g))]
    msg.cache_clear()
    return rows[0][1], {c:d for c,_,d in rows}

def decode(c):
    g, stack = nx.Graph(), []
    for bit in bin(c)[2:]:
        if bit == '1':
            v = len(g)
            g.add_node(v)
            if stack:
                g.add_edge(stack[-1],v)
            stack.append(v)
        else:
            stack.pop()
    assert not stack
    return g

def rootcode(g,v=0,parent=-1):
    c = 1
    for z in sorted(rootcode(g,u,v) for u in g[v] if u!=parent):
        c = (c << z.bit_length()) | z
    return c<<1

def cf(p,h):
    return [(-1)**j*((p >> (W*j)) & MASK) for j in range(h//2+1)]

def ev(c,t):
    v = c[0]
    for a in c[1:]:
        v = v*t+a
    return v

def scaled(c):
    return [v << (2*B*j) for j,v in enumerate(c)]

def at(c,h,m):
    return ev(c,m*m)*(m if h%2 else 1)

def taylor(c,t):
    b = list(c)
    while len(b)>1:
        for i in range(1,len(b)):
            b[i] += t*b[i-1]
        yield b.pop()
    yield b[0]

def primitive(a):
    i = 0
    while i<len(a) and not a[i]:
        i += 1
    a = a[i:]
    if a:
        d = math.gcd(*a) * (1 if a[0]>0 else -1)
        a = [v//d for v in a]
    return a

def gcdpoly(a,b):
    a,b = primitive(a),primitive(b)
    while b:
        while len(a)>=len(b):
            x,y = a[0],b[0]
            a = primitive([y*a[i]-(x*b[i] if i<len(b) else 0)
                           for i in range(1,len(a))])
        a,b = b,a
    return a

def scan(h):
    M = max((k-1)**(h-k-1) for k in range(3,h))
    step = (4*S+M-1)//M
    data = {}
    for nt,g in enumerate(nx.nonisomorphic_trees(h),1):
        p,roots = forms(g)
        row = data.get(p)
        if row is None:
            c = scaled(cf(p,h))
            seed = m = int(S*np.linalg.eigvalsh(nx.to_numpy_array(g))[-1])
            while at(c,h,m)>0:
                m -= 1
                assert seed-m < 100
            while at(c,h,m+1)<=0:
                m += 1
                assert m-seed < 100
            a,b = m-step,m+1+step
            co = list(taylor(c,a*a))
            assert co[0]<0 and all(x>0 for x in co[1:])
            assert at(c,h,m)<=0<at(c,h,m+1)
            row = data[p] = [m,at(c,h,a),at(c,h,b),0,0,[],[]]
        m,pl,pu = row[:3]
        a,b = m-step,m+1+step
        for rc,d in roots.items():
            dc = scaled(cf(d,h-1))
            if pu-S*at(dc,h-1,b)>=0 or pl+S*at(dc,h-1,a)<=0:
                row[6].append(rc)
        z = len(roots)
        row[3] += z
        row[4] += z*(z+1)//2
        row[5].append(min(roots))

    cells = defaultdict(list)
    for p,row in data.items():
        cells[row[0]].append(p)
    nr = joins = same_tree = buckets = 0
    retained = []
    for m,ps in cells.items():
        groups = []
        for p in ps:
            for grp in groups:
                c = scaled(gcdpoly(cf(p,h),cf(grp[0],h)))
                lo,hi = ev(c,m*m),ev(c,(m+1)**2)
                if lo==0 or lo*hi<0:
                    grp.append(p)
                    break
            else:
                groups.append([p])
        for grp in groups:
            buckets += 1
            r = sum(data[p][3] for p in grp)
            nr += r
            joins += r*(r+1)//2
            same_tree += sum(data[p][4] for p in grp)
            dirty = [rc for p in grp for rc in data[p][6]]
            if dirty:
                retained.append(([t for p in grp for t in data[p][5]],dirty,r))
    print("scan",dict(n=2*h,M=M,trees=nt,rooted=nr,radii=buckets,joins=joins,
                      distinct_roots_same_tree=same_tree-nr,
                      nonisomorphic_limbs=joins-same_tree),flush=True)
    return M,retained

def full(p,h):
    a = [0]*(h+1)
    a[::2] = cf(p,h)
    return a

def trim(a):
    while a[-1]==0:
        a.pop()
    return tuple(a)

def channel(p,d,h,sign):
    a = full(p,h)
    a[1::2] = [sign*x for x in cf(d,h-1)]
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
    for j,x in enumerate(times(full(d,h-1),full(e,h-1))):
        a[j+2] -= x
    return trim(a)

@lru_cache(maxsize=2048)
def dyadic(c,bits):
    return tuple(v << (j*bits) for j,v in enumerate(c))

def above(c,m,bits):
    # Taylor shift followed by Descartes: exact because all roots are real.
    signs = [z>0 for z in taylor(dyadic(c,bits),m) if z]
    return sum(i!=j for i,j in zip(signs,signs[1:]))

def isolate(c,v,rank):
    bits = 36
    seed = int(v*(1<<bits))
    pad = 2
    while True:
        a,b = seed-pad,seed+pad
        na,nb = above(c,a,bits),above(c,b,bits)
        if na>=rank>nb:
            break
        pad *= 2
        assert pad < (1<<bits)
    assert a>0
    a <<= F-bits
    b <<= F-bits
    cc = dyadic(c,F)
    single = na==rank and nb==rank-1 and ev(cc,a)!=0 and ev(cc,b)!=0
    while b-a>1:
        m = (a+b)//2
        if single:
            z = ev(cc,m)
            if z==0:
                return m,m
            below = (z<0) == bool(rank%2)
        else:
            below = above(c,m,F)>=rank
        if below:
            a = m
        else:
            b = m
    return a,b

def diff(u,l):
    return u[0]-l[1],u[1]-l[0]

def exhibit(box):
    s = 1 << (F-72)
    return box[0]//s,-(-box[1]//s)

def ratio(box,G):
    return 10**6*box[0]//G[1],-(-10**6*box[1]//G[0])

@lru_cache(maxsize=512)
def matrix(rc):
    g = decode(rc)
    return nx.to_numpy_array(g,nodelist=list(range(len(g))))

def channels(rc,p,d,h):
    a = matrix(rc).copy()
    a[0,0] = -1
    l = isolate(channel(p,d,h,1),np.linalg.eigvalsh(a)[-1],1)
    a[0,0] = 1
    u = isolate(channel(p,d,h,-1),np.linalg.eigvalsh(a)[-1],1)
    return l,u

def direct(rc,sc,pr,sr,h):
    a = np.zeros((2*h,2*h))
    a[:h,:h],a[h:,h:] = matrix(rc),matrix(sc)
    a[0,h] = a[h,0] = 1
    vals = np.linalg.eigvalsh(a)
    c = joined(*pr,*sr,h)
    return diff(isolate(c,vals[-1],1),isolate(c,vals[-2],2))

def run(h):
    M,retained = scan(h)
    ck = {}
    for k in range(h):
        g = nx.path_graph(h-k)
        g.add_edges_from((h-k-1,i) for i in range(h-k,h))
        ck[k] = rootcode(g)
    comet = set(ck.values())
    gaps = {}
    for rc in comet:
        p,ds = forms(decode(rc))
        l,u = channels(rc,p,ds[rc],h)
        gaps[rc] = diff(u,l)
    best = min(comet,key=lambda x:gaps[x][0])
    G = gaps[best]
    assert G[1]*M <= Q and all(G[1]<gaps[x][0] for x in comet-{best})
    print("winner",2*h,[k for k in ck if ck[k]==best],"2^72 G",exhibit(G),flush=True)
    stats,near = Counter(),[]
    for trees,dirty,r in retained:
        dirty = set(dirty)
        props,owner = {},{}
        for tc in trees:
            p,ds = forms(decode(tc))
            for rc,d in ds.items():
                assert rc not in props
                props[rc],owner[rc] = (p,d),tc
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
                print("CANDIDATE DOUBLE",h,rc,exhibit(box),
                      "comet bounds",[(k,exhibit(gaps[x])) for k,x in ck.items()],flush=True)
            if box[0]<=8*G[1]:
                near.append((box,rc,rc,True))
        for rc,sc in combinations(props,2):
            if rc not in dirty and sc not in dirty:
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
            stats["mixed direct checks at 8G"] += 1
            assert box[1]>=low
            if box[0]<=G[1]:
                print("CANDIDATE MIXED",h,rc,sc,exhibit(box),
                      "comet bounds",[(k,exhibit(gaps[x])) for k,x in ck.items()],flush=True)
            if box[0]<=8*G[1]:
                near.append((box,rc,sc,owner[rc]==owner[sc]))
    assert stats["winning doubles"]==1
    print("counts",2*h,dict(stats),flush=True)
    for name,pred in (("noncomet",lambda a,b,s:a!=b or a not in comet),
                      ("mixed same tree",lambda a,b,s:a!=b and s),
                      ("nonisomorphic limbs",lambda a,b,s:not s)):
        seq = sorted(x for x in near if pred(*x[1:]))
        if not seq:
            print(name,"all strictly above 8G",flush=True)
            continue
        box,a,b,_ = seq[0]
        print(name,"within 8G",len(seq),"min ratio times 10^6",ratio(box,G),
              "2^72 gap",exhibit(box),"codes",a,b,
              "records not separated from min",sum(x[0][0]<=box[1] for x in seq),flush=True)
        for rc in sorted({a,b}):
            print("root 0, edges",sorted(decode(rc).edges()),flush=True)

for h in range(15,19):
    run(h)
```
