```python
import pathlib, tempfile, shutil
work = pathlib.Path(tempfile.mkdtemp(prefix="homogeneous_frontier_"))
src = r'''
from itertools import combinations, permutations
from functools import cache, lru_cache
from collections import defaultdict, Counter
from time import monotonic

@lru_cache(maxsize=65536)
def norm(p):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in p)

@cache
def owners(s):
    return tuple(i for i,n in enumerate(s) for _ in range(n))

@cache
def universe(s):
    own = owners(s)
    out = []
    def rec(p,m):
        i = len(p)//2
        if i == len(own):
            out.append(p)
            return
        xs = (p[-2],) if i and own[i]==own[i-1] else range(m+1)
        for x in xs:
            h = max(m,x+1)
            for y in range(h+1):
                if x != y:
                    rec(p+(x,y),max(h,y+1))
    rec((),0)
    out.sort(key=lambda p:(max(p,default=-1),p))
    return out, {p:i for i,p in enumerate(out)}, sum(max(p,default=-1)<4 for p in out)

@cache
def choices(s,W):
    o = owners(s)
    return tuple(I for k in (1,2,3) if len(o)+3-2*k<=W
                 for I in combinations(range(len(o)),k)
                 if len({o[i] for i in I})==k)

@cache
def layout(s,I):
    # Nonnegative entries refer to surviving old ports; negative entries to new ports.
    o = owners(s)
    groups = [tuple(j for j in range(len(o)) if o[j]==a and j not in I)
              for a in range(len(s))]
    groups.append(tuple(-1-j for j in range(3-len(I))))
    groups = sorted(filter(None,groups),key=len)
    return tuple(map(len,groups)), tuple(j for g in groups for j in g)

@cache
def rows(s,I,q):
    t,order = layout(s,I)
    P,_,n4 = universe(s)
    idx = universe(t)[1]
    out = []
    for p in (P if q==0 else P[:n4]):
        x = p[2*I[0]+1]
        if any(p[2*i+1]!=x for i in I[1:]):
            out.append(())
            continue
        a = tuple(p[2*i] for i in I)
        h = max(p)+1
        other = range(h+int(q==0 or h<q))
        if len(I)==3:
            bs = [()] if len(set(a))==2 else []
        elif len(I)==2:
            bs = [(b,) for b in (a if a[0]!=a[1] else other)
                  if b!=x and (a[0]!=a[1] or b!=a[0])]
        else:
            bs = [z for b in other if b!=x and b!=a[0]
                  for z in ((a[0],b),(b,a[0]),(b,b))]
        dest = set()
        for b in bs:
            pp = tuple(v for j in order for v in
                       ((p[2*j],p[2*j+1]) if j>=0 else (x,b[-1-j])))
            dest.add(idx[norm(pp)])
        out.append(tuple(dest))
    return out

@cache
def masks(s,I,q):
    return [sum(1<<j for j in r) for r in rows(s,I,q)]

def join(a,b):
    return a|b if a and b else a or b

class Image:
    def __init__(self,r):
        self.r = r
        self.n = (len(r)+7)//8
        self.blocks = []
        for i in range(0,len(r),8):
            b = r[i:i+8]
            if not any(b):
                continue
            b = list(b)+[0]*(8-len(b))
            tabs = []
            for part in (b[:4],b[4:]):
                tab = [0]
                for z in part:
                    tab += [join(v,z) for v in tab]
                tabs.append(tab)
            self.blocks.append((i//8,*tabs))
    def __call__(self,S):
        a = 0
        if 2*S.bit_count()<len(self.blocks):
            while S:
                b = S & -S
                a |= self.r[b.bit_length()-1]
                S ^= b
        else:
            z = S.to_bytes(self.n,'little')
            for i,lo,hi in self.blocks:
                v = z[i]
                if v:
                    a |= lo[v&15] | hi[v>>4]
        return a

@cache
def macro(s,I,J,q):
    t = layout(s,I)[0]
    b = masks(t,J,q)
    def row(js):
        v = 0
        for j in js:
            v |= b[j]
        return v
    return Image([row(js) for js in rows(s,I,q)])

@cache
def actions(s,W):
    return tuple((I,J,layout(t,J)[0]) for I in choices(s,W)
                 for t in (layout(s,I)[0],) for J in choices(t,W))

@cache
def symmetries(s):
    o = owners(s)
    P,idx,_ = universe(s)
    out = []
    for perm in permutations(range(len(o))):
        if perm==tuple(range(len(o))):
            continue
        if any((o[i]==o[j])!=(o[perm[i]]==o[perm[j]])
               for i in range(len(o)) for j in range(i)):
            continue
        ix = tuple(v for j in perm for v in (2*j,2*j+1))
        out.append(Image([1<<idx[norm(tuple(p[i] for i in ix))] for p in P]))
    return out

def graph(path):
    adj = [set()]
    s,ports = (3,),[0,0,0]
    for v,I in enumerate(path,1):
        inside = [ports[i] for i in I]
        assert len(set(inside))==len(I)
        adj.append(set(inside))
        for u in inside:
            adj[u].add(v)
        s,order = layout(s,I)
        ports = [ports[j] if j>=0 else v for j in order]
    assert not ports and all(len(a)==3 for a in adj)
    return adj

def direct(adj,cap):
    n = len(adj)
    c = [-1]*n
    levels = [0]*(n+1)
    def rec(i,h):
        levels[i] += 1
        if i==n:
            return tuple(c)
        for x in range(min(h+1,cap)):
            if any(c[j]==x for j in adj[i]):
                continue
            c[i] = x
            ok = True
            for v in adj[i]:
                seen = {c[u] for u in adj[v]}
                if len(seen-{-1})>2 or (-1 not in seen and len(seen)!=2):
                    ok = False
                    break
            if ok:
                ans = rec(i+1,max(h,x+1))
                if ans is not None:
                    return ans
            c[i] = -1
        return None
    return rec(0,0),levels

def run(W=5,seconds=185,entry_cap=140000):
    start = monotonic()
    db = defaultdict(dict)
    memo = set()
    stats = Counter()
    def admit(s,F,U,path,dest):
        key = (s,F,U)
        if key in memo:
            return
        D = db[s]
        missing = U & ~D.get(F,0)
        if missing:
            for f,u in D.items():
                if f!=F and f&F==f:
                    missing &= ~u
                    if not missing:
                        break
        if len(memo)<180000:
            memo.add(key)
        if not missing:
            return
        D[F] = D.get(F,0)|U
        for perm in symmetries(s):
            f,u = perm(F),perm(U)
            D[f] = D.get(f,0)|u
        dest.append((s,F,missing,path))
        stats['admitted'] += 1

    s = (3,)
    root = [i for i,p in enumerate(universe(s)[0]) if len(set(p[1::2]))==2]
    assert len(root)==3
    I = (0,)
    def init(q):
        val = 0
        r = masks(s,I,q)
        for j in root:
            val |= r[j]
        return val
    layer = []
    admit(layout(s,I)[0],init(4),init(0),(I,),layer)
    n = 2
    print("width",W,"even-frontier universes (shape, four, unrestricted)",
          [(s,universe(s)[2],len(universe(s)[0])) for s in
           ((2,),(1,1),(2,2),(1,1,2),(1,1,1,1))],flush=True)
    while layer:
        nxt = []
        for z,(s,F,U,path) in enumerate(layer):
            if monotonic()-start>seconds or sum(map(len,db.values()))>entry_cap:
                print("BUDGET width",W,"last fully expanded order",n-2,
                      "current",n,"expanded",z,"of",len(layer),
                      "queued_next",len(nxt),"oriented tables",sum(map(len,db.values())),
                      "counts",dict(stats),flush=True)
                return
            for I,J,t in actions(s,W):
                u = macro(s,I,J,0)(U)
                if not u:
                    continue
                f = macro(s,I,J,4)(F)
                if t:
                    if not f:
                        stats['open_empty_four_nonempty_witness'] += 1
                    admit(t,f,u,path+(I,J),nxt)
                else:
                    stats['witness_closures'] += 1
                    if not f:
                        adj = graph(path+(I,J))
                        print("HIT path",path+(I,J),"adjacency",
                              [sorted(a) for a in adj],flush=True)
                        c,depth = direct(adj,len(adj))
                        assert c and all(c[v] not in {c[u] for u in a}
                                         and len({c[u] for u in a})==2
                                         for v,a in enumerate(adj))
                        bad,depth4 = direct(adj,4)
                        assert bad is None
                        print("colouring",c,"four DFS levels",depth4,flush=True)
                        return
        print("expanded order",n,"representatives",len(layer),"next",len(nxt),
              "oriented tables",sum(map(len,db.values())),"witness closures",
              stats['witness_closures'],"elapsed",round(monotonic()-start,1),flush=True)
        layer = nxt
        n += 2
    print("SATURATED width",W,"counts",dict(stats),"tables by shape",
          {s:len(D) for s,D in db.items()},flush=True)

if __name__=="__main__":
    run()
'''
file = work / "frontier.py"
file.write_text(src)
print("engine",file,"native compiler",shutil.which("g++") or shutil.which("clang++"),flush=True)
exec(compile(src,str(file),"exec"),{"__name__":"__main__"})
```
