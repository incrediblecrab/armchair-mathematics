```python
import itertools
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np

start = monotonic()
S = "abcd"
swap = str.maketrans("cd", "dc")
# Encode the four simple-coroot evaluations of u^{-1} rho, with rho regular.
# Right multiplication by b adds v_b to each leaf; multiplication by a
# leaf adds twice its evaluation to b. The reflected coordinate is negated.
B = 1 << 14
P = [1 << (15*i) for i in range(4)]
E = (B+1)*sum(P)
adj = [[(1,2)], [(0,1),(2,1),(3,1)], [(1,2)], [(1,2)]]
delta = [sum(c*P[j] for j,c in adj[s])-2*P[s] for s in range(4)]

def coord(x,s):
    return ((x >> (15*s)) & (2*B-1))-B

def step(x,s):
    v = coord(x,s)
    for value in [-v]+[coord(x,j)+c*v for j,c in adj[s]]:
        if np.any((value < -B) | (value >= B)):
            raise ArithmeticError("packed coordinate out of range")
    return x+delta[s]*v

@lru_cache(None)
def element(word):
    x, length = E, 0
    for ch in word:
        s = S.index(ch)
        length += 1 if coord(x,s)>0 else -1
        x = int(step(x,s))
    return x,length

def spelling(x, reverse_priority=False):
    x = int(x)
    out = []
    order = range(4) if reverse_priority else range(3,-1,-1)
    while x != E:
        s = next(s for s in order if coord(x,s)<0)
        out.append(S[s])
        x = int(step(x,s))
    return "".join(reversed(out))

def interval(word):
    a = np.array([E],np.int64)
    for ch in word:
        s = S.index(ch)
        a = np.union1d(a,step(a[coord(a,s)>0],s))
    return a

@lru_cache(32)
def parent_interval(word):
    return interval(word)

class Graph:
    def __init__(self,word):
        self.word = word
        self.L = len(word)
        self.keys = keys = interval(word)
        self.n = n = len(keys)
        ext = np.append(keys,np.iinfo(np.int64).max)
        R = np.empty((4,n),np.int32)
        last = np.full(n,4,np.uint8)
        for s in range(4):
            image = step(keys,s)
            i = np.searchsorted(keys,image)
            R[s] = np.where(ext[i]==image,i,n)
            descent = coord(keys,s)<0
            assert np.all(R[s,descent]<n)
            last[descent] = s
        identity = int(np.searchsorted(keys,E))
        assert np.count_nonzero(last==4)==1 and last[identity]==4
        p = R[np.minimum(last,3),np.arange(n)]
        p[identity] = identity
        length = (p!=identity).astype(np.int32)
        while np.any(p!=identity):
            length += length[p]
            p = p[p]
        assert length.max()==self.L
        perm = np.argsort(length,kind="stable")
        self.number = num = np.empty(n+1,np.int32)
        num[perm] = np.arange(n,dtype=np.int32)
        num[n] = n
        self.key = keys[perm]
        self.length = length[perm]
        self.off = off = np.r_[0,np.cumsum(np.bincount(length))]
        assert off[-1]-off[-2]==1 and self.key[-1]==element(word)[0]
        R = num[R[:,perm]]
        last = last[perm]
        self.down = down = [np.empty((1,0),np.int32)]
        for l in range(1,self.L+1):
            lo,hi = off[l:l+2]
            m = np.empty((hi-lo,l),np.int32)
            for s in range(4):
                j = np.flatnonzero(last[lo:hi]==s)
                if not len(j):
                    continue
                parent = R[s,lo+j]
                assert np.all((parent>=off[l-1]) & (parent<lo))
                m[j,0] = parent
                # For u=p*s reduced, delete its last letter, or delete
                # any letter of p and append s, WITHOUT requiring reduction.
                m[j,1:] = R[s,down[l-1][parent-off[l-1]]]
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

    def flags(self,pos,propagate):
        detector = np.zeros(self.n,bool)
        cover = detector.copy()
        reach = pos.copy()
        for l in range(self.L,0,-1):
            prev,lo,hi = self.off[l-1:l+2]
            m = self.down[l]
            a = m[pos[lo:hi]]
            detector[a] = True
            cover[a[a>=prev]] = True
            if propagate:
                reach[m[(m>=prev) & reach[lo:hi,None]]] = True
        return detector,cover,reach

    def upper(self,x):
        for l in range(int(self.length[x])+1,self.L+1,2):
            for j in np.flatnonzero(np.any(self.down[l]==x,axis=1)):
                yield int(self.off[l]+j)

    def name(self,x):
        return spelling(self.key[x])

def direct_certificate(G,x,q,reach):
    # Independent degree calculation: enumerate left inversion reflections
    # from a second prefix-consistent choice of reduced words. Every edge
    # label occurs among the inversions of its higher endpoint.
    def point(word,v=(1,1,1,1)):
        a = list(v)
        for ch in word:
            s = S.index(ch)
            t = a[s]
            a[s] = -t
            for j,c in adj[s]:
                a[j] += c*t
        return tuple(a)
    refs = set()
    members = {}
    for i,k in enumerate(G.key):
        v = tuple(int(coord(k,s)) for s in range(4))
        members[v] = i
        a = list(v)
        letters = []
        while any(t<0 for t in a):
            s = next(j for j in range(4) if a[j]<0)
            a = list(point(S[s],a))
            letters.append(S[s])
        u = "".join(reversed(letters))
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
        j = next(j for j in G.upper(i) if G.length[j]==G.length[i]+1 and reach[j])
        u = G.name(j)
        assert any(point(u[:h]+u[h+1:])==point(G.name(i)) for h in range(len(u)))
        chain.append(j)
    z = chain[-1]
    dz = len(neighbors(z))
    assert dz==G.L+q[z] and dz>G.L
    print("CERTIFICATE",dict(J=[],w=G.word,x=G.name(x),degree=len(N),
          upward=[(G.name(i),len(neighbors(i))) for i in up],
          cover_chain=[G.name(i) for i in chain],z_degree=dz),flush=True)

example_seen = False
def analyze(w,parents,mult,stats,stages):
    global example_seen
    G = Graph(w)
    d = G.degrees()
    q = d-G.L
    assert q.min()>=0 and q[-1]==0
    det,cov,reach = G.flags(q>0,True)
    hard = (q==0)&reach&~cov
    fail = hard&~det
    for key,v in dict(tops=1,pairs=G.n,zeros_below_positive=((q==0)&reach).sum(),
                      without_positive_cover=hard.sum(),failures=fail.sum()).items():
        stats[key] += mult*int(v)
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
        olddet,oldcov,_ = G.flags(old&(qh>0),False)
        surviving,_,_ = G.flags(old&(q>0),False)
        stats["parent_top_pairs"] += mult
        base = old & ~oldcov
        for label,select in [
            ("old_zero_with_detector",(qh==0)&olddet),
            ("old_zero_without_detector",(qh==0)&~olddet),
            ("old_positive",qh>0)]:
            a = base & select
            b = a & (g==2-qh)
            c = b & ~surviving
            new = c & det
            missed = c & ~det & reach
            regular = c & ~det & ~reach
            counts = (a,b,c,new,regular,missed)
            for j,f in enumerate(counts):
                stages[label,j] += mult*int(np.count_nonzero(f))
            if label=="old_zero_with_detector" and np.any(c) and not example_seen:
                x = int(np.flatnonzero(new if np.any(new) else c)[0])
                U = list(G.upper(x))
                print("OLD DETECTORS CLEARED",dict(H=H,w=w,x=G.name(x),
                      base_degrees=(int(dh[x]),int(d[x])),
                      old_upward_word_qH_gain_qw=[
                          (G.name(y),int(qh[y]),int(g[y]),int(q[y])) for y in U if old[y]],
                      new_upward_word_qw=[(G.name(y),int(q[y])) for y in U if not old[y]],
                      positive_above=bool(reach[x])),flush=True)
                example_seen = True

def insertions(k):
    groups = {}
    for leaves in itertools.product("cd",repeat=k):
        if len(set(leaves))!=2:
            continue
        H = "".join("bab"+s for s in leaves)+"bab"
        # Its projection has no available braid or commutation move, hence
        # has a unique reduced word. These are all length-preserving lifts.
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
    print("SYMMETRIC",k,"reduced",w,"length",l,dict(stats),flush=True)

print("Stage columns: no old positive cover; base zero after insertion; "
      "all old upward neighbors now zero; detected by new neighbor; "
      "no positivity above; missed positivity.",flush=True)
for k in (2,3,4):
    symmetric(k)
for k in range(2,7):
    reps = insertions(k)
    stats,stages = Counter(),Counter()
    print("INSERTION ORBITS",k,len(reps),flush=True)
    for w,parents,mult in reps:
        analyze(w,parents,mult,stats,stages)
    print("INSERTION",k,dict(stats),
          {name:[stages[name,j] for j in range(6)] for name in sorted({s for s,j in stages})},
          "elapsed",round(monotonic()-start,1),flush=True)
```
