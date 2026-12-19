```python
from collections import Counter
from itertools import product
from array import array
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix

start = monotonic()

class Group:
    # Key of w: simple-coroot coordinates of w^{-1} rho, with rho regular dominant.
    def __init__(self, k):
        self.k = k
        self.pt = [(1, 1, 1)]
        self.index = {self.pt[0]: 0}
        self.length = [0]
        self.go = [[-1]*3]
        self.down = [()]

    def step(self, i, s):
        j = self.go[i][s]
        if j >= 0:
            return j
        a, b, c = self.pt[i]
        if s == 0:
            v, p = a, (-a, b+a, c+2*self.k*a)
        elif s == 1:
            v, p = b, (a+b, -b, c+self.k*b)
        else:
            v, p = c, (a+2*c, b+c, -c)
        assert v
        L = self.length[i] + (1 if v > 0 else -1)
        j = self.index.get(p)
        if j is None:
            j = len(self.pt)
            self.index[p] = j
            self.pt.append(p)
            self.length.append(L)
            self.go.append([-1]*3)
            self.down.append(None)
        else:
            assert self.length[j] == L
        self.go[i][s], self.go[j][s] = j, i
        return j

    def apply(self, word, i=0):
        for s in word:
            i = self.step(i, s)
        return i

    def descent(self, i):
        a,b,c = self.pt[i]
        if a < 0: return 0
        if b < 0: return 1
        assert c < 0
        return 2

    def word(self, i):
        rev = []
        while i:
            s = self.descent(i)
            rev.append(s)
            i = self.step(i, s)
        return tuple(reversed(rev))

    def text(self, i):
        return ''.join('abc'[s] for s in self.word(i)) or 'e'

    def deletions(self, i):
        D = self.down[i]
        if D is None:
            s = self.descent(i)
            p = self.step(i, s)
            # Delete in the prefix and reappend s, even when that shortens;
            # deleting the final s instead gives p.
            D = (p,) + tuple(self.step(d, s) for d in self.deletions(p))
            assert len(D) == len(set(D)) == self.length[i]
            self.down[i] = D
        return D

def dihedral(a,b,m):
    return [()] + [tuple((a,b)[(j+h)%2] for j in range(n))
                   for n in range(1,m+1) for h in range(1 if n==m else 2)]

def coset(g, u):
    vertices = {g.apply(k, p) for h in H for p in [g.apply(u, g.apply(h))]
                for k in K}
    L = max(g.length[v] for v in vertices)
    top, = [v for v in vertices if g.length[v] == L]
    return top, vertices

def unpack(masks, B):
    width = (B+7)//8
    raw = b''.join(m.to_bytes(width,'little') for m in masks)
    return np.unpackbits(np.frombuffer(raw,np.uint8).reshape(-1,width),
                         axis=1,bitorder='little')[:,:B].astype(bool)

def propagate(masks, covers):
    for i in range(len(masks)-1,-1,-1):
        m = masks[i]
        if m:
            for j in covers[i]:
                masks[j] |= m

stats, hist, sample = {}, {}, {}

def search(g, maximum, tops, tags, depth_split=False):
    vs = {0}
    for s in g.word(maximum):
        vs.update([g.step(v,s) for v in vs])
    vs = sorted(vs, key=lambda v:(g.length[v],v))
    ix = {v:i for i,v in enumerate(vs)}
    N, B = len(vs), len(tops)
    lens = [g.length[v] for v in vs]
    L = np.array(lens, dtype=np.int32)[:,None]
    TL = np.array([g.length[v] for v in tops],dtype=np.int32)[None,:]
    edges, ptr, covers = array('i'), [0], []
    for i,v in enumerate(vs):
        row = [ix[d] for d in g.deletions(v)]
        edges.extend(row)
        ptr.append(len(edges))
        covers.append(tuple(j for j in row if lens[j]+1 == lens[i]))
    A = csr_matrix((np.ones(len(edges),dtype=np.int16),
                    np.frombuffer(edges,dtype=np.int32), np.array(ptr,dtype=np.int32)),
                   shape=(N,N)).T.tocsr()
    assert np.diff(A.indptr).max() < 32767
    masks = [0]*N
    for b,v in enumerate(tops):
        masks[ix[v]] |= 1<<b
    propagate(masks, covers)
    member = unpack(masks,B)
    assert member[0].all()
    q = (A @ member.astype(np.int16)) + L - TL
    assert (q[member] >= 0).all()
    assert int(q[member].sum()) == int(np.where(member,2*L-TL,0).sum())
    pos = member & (q>0)
    packed = np.packbits(pos,axis=1,bitorder='little')
    markers = [int.from_bytes(r,'little') for r in packed]
    propagate(markers,covers)
    reached = unpack(markers,B)
    assert not (reached & ~member).any()
    qual = reached & ~pos
    detectors = A @ pos.astype(np.int16) if qual.any() else None
    for tag in dict.fromkeys(tags):
        cols = np.array([t==tag for t in tags])[None,:]
        for name,band in ([(tag+'/0..7',TL-L<=7),(tag+'/8+',TL-L>=8)]
                          if depth_split else [(tag,True)]):
            active = member & cols & band
            hit = qual & active
            S = stats.setdefault(name,Counter())
            F = hist.setdefault(name,Counter())
            S['tops'] += int(cols.sum())
            S['pairs'] += int(active.sum())
            S['positive'] += int((active & pos).sum())
            S['zero'] += int((active & ~pos).sum())
            S['reached_zero'] += int(hit.sum())
            S['tops_with_reached_zero'] += int(hit.any(axis=0).sum())
            S['tops_with_positive'] += int((active & pos).any(axis=0).sum())
            S['max_q'] = max(S['max_q'],int(q[active].max(initial=0)))
            if not hit.any():
                continue
            values,counts = np.unique(detectors[hit],return_counts=True)
            F.update({int(v):int(n) for v,n in zip(values,counts)})
            best = int(values[0])
            if name in sample and sample[name]['detectors'] <= best:
                continue
            x,b = map(int,np.argwhere(hit & (detectors==best))[0])
            z = x
            def up(i):
                return A.indices[A.indptr[i]:A.indptr[i+1]]
            while not pos[z,b]:
                z = next(int(j) for j in up(z) if lens[j]==lens[z]+1 and reached[j,b])
            sample[name] = dict(detectors=best, w=g.text(tops[b]), x=g.text(vs[x]),
                                z=g.text(vs[z]), length_w=int(TL[0,b]),
                                interval_size=int(member[:,b].sum()),
                                q_x=int(q[x,b]), q_z=int(q[z,b]),
                                upward_word_degree=[(g.text(vs[j]),int(q[j,b]+TL[0,b]))
                                                    for j in up(x) if member[j,b]])
            if best == 0:
                print("CANDIDATE J=empty",name,sample[name],flush=True)

def show(*names):
    for n in names:
        print(n, dict(stats.get(n,{})), 'detector_hist',dict(sorted(hist.get(n,{}).items())),
              'minimum_example',sample.get(n),flush=True)

a,b,c = 0,1,2
ac,ca = (a,c),(c,a)
g = Group(1)
logged = [g.apply(ac*i+(b,)+ca*j+(b,)+ac*k)
          for i,j,k in product(range(1,4),repeat=3)]
assert len(set(logged)) == 27
search(g,logged[-1],logged,['marker']*27,True)
show('marker/0..7','marker/8+')

g = Group(3)
H,K = dihedral(a,b,3),dihedral(b,c,6)
ball = frontier = {0}
for n in range(8):
    nxt = {g.step(v,s) for v in frontier for s in (a,b,c)}
    frontier = nxt-ball
    ball = ball|frontier
mins = []
for v in sorted(ball,key=lambda v:(g.length[v],v)):
    if min(g.pt[v][1:]) < 0:
        continue
    u = g.word(v)
    inv = g.apply(reversed(u))
    if min(g.pt[inv][:2]) > 0:
        mins.append(u)
assert len(mins)==51, len(mins)
seen = set()
for u in mins:
    maximum,C = coset(g,u)
    assert maximum not in seen
    seen.add(maximum)
    ts = sorted(C)
    search(g,maximum,ts,['old-max' if v==maximum else 'proper-trim' for v in ts])
show('old-max','proper-trim')
print('elapsed after old families',round(monotonic()-start,1),flush=True)

families = {
    'one-b': [ca*i+(b,)+ca*j for i,j in product(range(1,9),repeat=2)],
    'two-b': [ca*i+(b,)+ac*j+(b,)+ca*k for i,j,k in product(range(1,5),repeat=3)],
    'periodic': [((c,b)*j+ca)*n for j in range(3) for n in range(1,16//(2*j+2)+1)]
}
for name,cores in families.items():
    distinct = set()
    new = 0
    for idx,u in enumerate(sorted(cores,key=lambda u:(len(u),u)),1):
        maximum,C = coset(g,u)
        distinct.add(maximum)
        if maximum not in seen:
            seen.add(maximum)
            new += 1
            ts = sorted(C)
            search(g,maximum,ts,[name]*len(ts))
        if idx%16==0:
            print('progress',name,idx,'/',len(cores),'new cosets',new,
                  'pairs',stats.get(name,{}).get('pairs',0),
                  'seconds',round(monotonic()-start,1),flush=True)
    print(name,'raw cores',len(cores),'distinct cosets',len(distinct),
          'previously untested cosets',new,flush=True)
    show(name)
print('COMPLETE',len(seen),'distinct (3,6,infty) double cosets',
      'seconds',round(monotonic()-start,1),flush=True)
```
