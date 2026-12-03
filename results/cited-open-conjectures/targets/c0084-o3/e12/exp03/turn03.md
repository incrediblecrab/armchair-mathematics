```python
import itertools
from collections import Counter
from functools import lru_cache
from math import isqrt
from time import monotonic
import numpy as np

start = monotonic()
S = "abcd"
swap = str.maketrans("cd", "dc")
leaves = (0, 2, 3)
slot = {s:i for i,s in enumerate(leaves)}
B = 1 << 20
P = tuple(1 << (21*i) for i in range(3))
E = (B+1)*sum(P)

# With leaf evaluations A,C,D and center evaluation b, let T=b+A+C+D.
# T^2-A^2-C^2-D^2=13, T>0: leaf steps preserve T; a center step
# sends T to 2T-(A+C+D)>0. Thus the three packed leaves are an exact key.
def leaf(x,i):
    return ((x >> (21*i)) & (2*B-1))-B

def value(x,s):
    if s!=1:
        return leaf(x,slot[s])
    a,c,d = (leaf(x,i) for i in range(3))
    h = 13+a*a+c*c+d*d
    if isinstance(x,np.ndarray):
        t = np.sqrt(h).astype(np.int64)
        assert np.all(t*t==h)
    else:
        t = isqrt(h)
        assert t*t==h
    return t-a-c-d

def step(x,s,v=None):
    if v is None:
        v = value(x,s)
    if s!=1:
        assert np.all(v!=-B)
        return x-(2*P[slot[s]])*v
    for i in range(3):
        y = leaf(x,i)+v
        assert np.all((y>=-B)&(y<B))
    return x+sum(P)*v

@lru_cache(None)
def element(u):
    x,L = E,0
    for ch in u:
        s = S.index(ch)
        v = value(x,s)
        assert v!=0
        L += 1 if v>0 else -1
        x = int(step(x,s,v))
    return x,L

def spelling(x):
    x = int(x)
    out = []
    while x!=E:
        s = next(s for s in (3,2,1,0) if value(x,s)<0)
        out.append(S[s])
        x = int(step(x,s))
    return "".join(out[::-1])

def interval(u):
    a = np.array([E],np.int64)
    for ch in u:
        s = S.index(ch)
        v = value(a,s)
        pos = v>0
        a = np.union1d(a,step(a[pos],s,v[pos]))
    return a

@lru_cache(40)
def parent_interval(u):
    return interval(u)

class Graph:
    def __init__(self,w):
        self.w = w
        self.L = L = len(w)
        self.keys = keys = interval(w)
        self.n = n = len(keys)
        R = np.empty((4,n),np.int32)
        last = np.full(n,4,np.uint8)
        for s in range(4):
            v = value(keys,s)
            y = step(keys,s,v)
            j = np.searchsorted(keys,y)
            hit = (j<n)&(keys[np.minimum(j,n-1)]==y)
            R[s] = np.where(hit,j,n)
            assert np.all(hit[v<0]) and np.all(v!=0)
            last[v<0] = s
        e = int(np.searchsorted(keys,E))
        assert np.count_nonzero(last==4)==1 and last[e]==4
        p = R[np.minimum(last,3),np.arange(n)]
        p[e] = e
        length = (np.arange(n)!=e).astype(np.int32)
        while np.any(p!=e):
            length += length[p]
            p = p[p]
        assert length.max()==L
        perm = np.argsort(length,kind="stable")
        self.number = num = np.empty(n+1,np.int32)
        num[perm] = np.arange(n,dtype=np.int32)
        num[n] = n
        self.key = keys[perm]
        self.length = length[perm]
        self.off = off = np.r_[0,np.cumsum(np.bincount(length))]
        assert off[-1]-off[-2]==1 and self.key[-1]==element(w)[0]
        R = num[R[:,perm]]
        last = last[perm]
        self.down = down = [np.empty((1,0),np.int32)]
        for l in range(1,L+1):
            lo,hi = off[l:l+2]
            m = np.empty((hi-lo,l),np.int32)
            for s in range(4):
                j = np.flatnonzero(last[lo:hi]==s)
                if len(j):
                    p = R[s,lo+j]
                    assert np.all((p>=off[l-1])&(p<lo))
                    m[j,0] = p
                    # Delete any letter of p in p*s, and append s even if
                    # the deletion or the resulting expression is nonreduced.
                    m[j,1:] = R[s,down[l-1][p-off[l-1]]]
            assert m.max()<lo
            down.append(m)

    def degrees(self,inside=None):
        d = self.length.copy()
        for l,m in enumerate(self.down[1:],1):
            lo,hi = self.off[l:l+2]
            a = m if inside is None else m[inside[lo:hi]]
            b = np.bincount(a.ravel())
            d[:len(b)] += b
        return d

    def flags(self,pos,propagate=False):
        nearest = np.full(self.n,100,np.int16)
        reach = pos.copy() if propagate else None
        for l in range(self.L,0,-1):
            prev,lo,hi = self.off[l-1:l+2]
            m = self.down[l]
            nearest[m[pos[lo:hi]]] = l
            if propagate:
                reach[m[(m>=prev)&reach[lo:hi,None]]] = True
        return nearest,reach

    def upper(self,x):
        for l in range(int(self.length[x])+1,self.L+1,2):
            for j in np.flatnonzero(np.any(self.down[l]==x,axis=1)):
                yield int(self.off[l]+j)

    def name(self,x):
        return spelling(self.key[x])

def direct_certificate(G,x,q,reach):
    # Independent unrestricted integer action and literal left-reflection test.
    def point(u,v=(1,1,1,1)):
        a = list(v)
        for ch in u:
            s = S.index(ch)
            t = a[s]
            a[s] = -t
            if s==1:
                for j in leaves:
                    a[j] += t
            else:
                a[1] += 2*t
        return tuple(a)
    refs,members = set(),{}
    for i,k in enumerate(G.key):
        v = tuple(int(value(int(k),s)) for s in range(4))
        members[v] = i
        a,rev = v,[]
        while min(a)<0:
            s = next(j for j in range(4) if a[j]<0)
            rev.append(S[s])
            a = point(S[s],a)
        u = "".join(rev[::-1])
        if u:
            refs.add(point(u+u[:-1][::-1]))
    def neighbors(i):
        u = G.name(i)
        return {members[v] for t in refs if (v:=point(u,t)) in members}
    N = neighbors(x)
    up = sorted(i for i in N if G.length[i]>G.length[x])
    assert set(up)==set(G.upper(x)) and len(N)==G.L
    assert all(len(neighbors(i))==G.L for i in up)
    chain = [x]
    while q[chain[-1]]==0:
        i = chain[-1]
        j = next(z for z in G.upper(i) if G.length[z]==G.length[i]+1 and reach[z])
        u = G.name(j)
        assert any(point(u[:h]+u[h+1:])==point(G.name(i)) for h in range(len(u)))
        chain.append(j)
    z = chain[-1]
    dz = len(neighbors(z))
    assert dz==G.L+q[z] and dz>G.L
    print("CERTIFICATE",dict(J=[],w=G.w,x=G.name(x),degree=len(N),
          upward=[(G.name(i),len(neighbors(i))) for i in up],
          cover_chain=[G.name(i) for i in chain],z_degree=dz),flush=True)

examples = set()
def analyze(w,parents,mult,stats,stages):
    G = Graph(w)
    d = G.degrees()
    q = d-G.L
    assert q.min()>=0 and q[-1]==0
    near,reach = G.flags(q>0,True)
    at_risk = (q==0)&reach
    fail = at_risk & (near==100)
    for key,v in dict(tops=1,pairs=G.n,zeros_below_positive=at_risk.sum(),
                      failures=fail.sum()).items():
        stats[key] += mult*int(v)
    for r,n in zip(*np.unique((near-G.length)[at_risk & ~fail],return_counts=True)):
        stats[f"first_rise_{r}"] += mult*int(n)
    if np.any(fail):
        direct_certificate(G,int(np.flatnonzero(fail)[0]),q,reach)
        raise SystemExit
    for H in parents:
        keys = parent_interval(H)
        loc = np.searchsorted(G.keys,keys)
        assert np.array_equal(G.keys[loc],keys) and G.L==len(H)+2
        old = np.zeros(G.n,bool)
        old[G.number[loc]] = True
        dh = G.degrees(old)
        qh = dh-len(H)
        g = d-dh
        assert np.all(qh[old]>=0) and np.all(g[old]>=0)
        assert np.array_equal(q[old],(qh+g-2)[old])
        oh,_ = G.flags(old&(qh>0))
        ow,_ = G.flags(old&(q>0))
        stats["parent_top_pairs"] += mult
        base = old & (oh!=G.length+1)
        for label,select in [
            ("old_zero_with_detector",(qh==0)&(oh<100)),
            ("old_zero_without_detector",(qh==0)&(oh==100)),
            ("old_positive",qh>0)]:
            a = base & select
            b = a & (g==2-qh)
            c = b & (ow==100)
            new = c & (near<100)
            regular = c & ~reach
            missed = c & reach & (near==100)
            assert c.sum()==new.sum()+regular.sum()+missed.sum()
            for j,f in enumerate((a,b,c,new,regular,missed)):
                stages[label,j] += mult*int(np.count_nonzero(f))
            if label=="old_zero_with_detector":
                for tag,mask in (("new_detector",new),("regular",regular)):
                    if tag not in examples and np.any(mask):
                        x = int(np.flatnonzero(mask)[0])
                        U = list(G.upper(x))
                        print("OLD DETECTORS CLEARED",tag,dict(H=H,w=w,x=G.name(x),
                              base_degrees=(int(dh[x]),int(d[x])),
                              old_upward_word_qH_gain_qw=[
                                 (G.name(y),int(qh[y]),int(g[y]),int(q[y])) for y in U if old[y]],
                              new_upward_word_qw=[(G.name(y),int(q[y])) for y in U if not old[y]],
                              positive_above=bool(reach[x])),flush=True)
                        examples.add(tag)

def insertions(k):
    groups = {}
    for leaves_ in itertools.product("cd",repeat=k):
        if len(set(leaves_))!=2:
            continue
        H = "".join("bab"+s for s in leaves_)+"bab"
        assert element(H)[1]==len(H)
        for i in range(len(H)+1):
            w = H[:i]+"cd"+H[i:]
            key,l = element(w)
            if l==len(H)+2:
                groups.setdefault(key,(w,set()))[1].add(H)
    reps = []
    for key,(w,parents) in groups.items():
        orb = {element(v)[0] for v in
               (w,w[::-1],w.translate(swap),w[::-1].translate(swap))}
        assert orb<=groups.keys() and all(len(groups[t][1])==len(parents) for t in orb)
        if key==min(orb):
            reps.append((w,sorted(parents),len(orb)))
    assert sum(n for _,_,n in reps)==len(groups)
    return reps

def symmetric(k):
    p = "babc"*k+"bab"
    raw = p+"cd"+p.translate(swap)[::-1]
    key,l = element(raw)
    w = spelling(key)
    assert len(w)==l and element(w)==(key,l)
    assert element(raw.replace("d","c"))==(E,0)
    stats = Counter()
    analyze(w,[],1,stats,Counter())
    print("SYMMETRIC",k,w,l,dict(stats),flush=True)

def totals(k,i,stats,stages):
    print("INSERTION",k,"orbits_done",i,dict(stats),
          {name:[stages[name,j] for j in range(6)] for name in sorted({s for s,j in stages})},
          "elapsed",round(monotonic()-start,1),flush=True)

for k in (2,3,4):
    symmetric(k)
print("Stage columns: no old positive cover; base zero after insertion; "
      "all old upward neighbors now zero; detected by new neighbor; "
      "no positivity above; missed positivity.",flush=True)
for k in range(2,7):
    reps = insertions(k)
    stats,stages = Counter(),Counter()
    print("INSERTION ORBITS",k,len(reps),flush=True)
    for i,(w,parents,mult) in enumerate(reps,1):
        analyze(w,parents,mult,stats,stages)
        if i%20==0 or i==len(reps) or monotonic()-start>273:
            totals(k,i,stats,stages)
        if monotonic()-start>273:
            raise SystemExit
```
