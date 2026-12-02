```python
import numpy as np
from collections import Counter

edges = [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]
A = 2*np.eye(8, dtype=np.int16)
for i,j in edges:
    A[i-1,j-1] = A[j-1,i-1] = -1
cart = A.tolist()
def s(v,i):
    k = v[i]
    return tuple(a-k*b for a,b in zip(v,cart[i])) if k else v

om7 = (0,0,0,0,0,0,1,0)
lam = (0,0,0,0,0,0,1,1)
points, oldweight, parent, gen, rank = [lam], [om7], [-1], [-1], [0]
index, simple = {lam:0}, []
for x,p in enumerate(points):
    row = []
    for i in range(8):
        v = s(p,i)
        y = index.get(v)
        if y is None:
            y = index[v] = len(points)
            points.append(v)
            oldweight.append(s(oldweight[x],i))
            parent.append(x)
            gen.append(i)
            rank.append(rank[x]+1)
        row.append(y)
    simple.append(row)
N = len(points)
assert N == 13440
S = np.array(simple,dtype=np.int16).T.copy()
L = np.array(rank,dtype=np.int16)
def aword(x):
    out = []
    while x:
        out.append(gen[x])
        x = parent[x]
    return out

p, seq = (1,)*8, []
while any(p[i]>0 for i in range(6)):
    i = next(i for i in range(6) if p[i]>0)
    seq.append(i)
    p = s(p,i)
suffix = seq[::-1]
assert len(suffix) == 36
def word(x):
    return ''.join(str(i+1) for i in aword(x)+suffix)

units = np.eye(8,dtype=np.int16)
roots = [tuple(r) for r in units]
seen = set(roots)
for rr in roots:
    b = np.array(rr,dtype=np.int16)
    for i,k in enumerate(A@b):
        if k<0:
            c = b.copy()
            c[i] -= k
            u = tuple(c)
            if u not in seen:
                seen.add(u)
                roots.append(u)
roots.sort(key=lambda r:(sum(map(int,r)),r))
assert len(roots)==120
R = np.array(roots,dtype=np.int16)
RT = np.vstack((R,-R))
ri = {tuple(b):i for i,b in enumerate(RT)}
es = [ri[tuple(b)] for b in units]
rp = np.empty((120,240),dtype=np.int16)
act = np.empty((120,N),dtype=np.int16)
for t,b in enumerate(R):
    k = A@b
    image = RT - (RT@k)[:,None]*b
    rp[t] = [ri[tuple(c)] for c in image]
    if t in es:
        act[t] = S[es.index(t)]
    else:
        i = int(np.flatnonzero(k>0)[0])
        u = int(rp[es[i],t])
        assert u<t
        act[t] = S[i,act[u,S[i]]]
assert np.all(act[np.arange(120)[:,None],act]==np.arange(N))

# For x=a w_J, t x is maximal exactly when t a sends all simple J-roots positive.
im = np.empty((N,6),dtype=np.int16)
im[0] = es[:6]
for x in range(1,N):
    im[x] = rp[es[gen[x]],im[parent[x]]]
actual = np.ones((120,N),dtype=bool)
for j in range(6):
    actual &= rp[:,im[:,j]] < 120
gain = L[act]-L[None,:]
up = (actual & (gain>0)).T
cover = (actual & (gain==1)).T
T = act.T.copy()
U = [row[mask].tolist() for row,mask in zip(T,up)]
H = [row[mask].tolist() for row,mask in zip(T,cover)]
assert np.all((T==np.arange(N)[:,None]).sum(axis=1)==36)

fib = {}
for x,v in enumerate(oldweight):
    fib.setdefault(v,[]).append(x)
pairs = list(fib.values())
assert len(pairs)==6720 and all(len(f)==2 and rank[f[1]]==rank[f[0]]+1 for f in pairs)
bid, inv, mate = [0]*N, [], [0]*N
for k,(a,b) in enumerate(pairs):
    bid[a],bid[b] = 2*k,2*k+1
    inv.extend((a,b))
    mate[a],mate[b] = b,a
even = ((1<<N)-1)//3
odd = even<<1

# Bit bid[w] in B[x] means x<=w. Quotient covers lift to ambient covers.
B = [0]*N
for x in reversed(range(N)):
    b = 1<<bid[x]
    for y in H[x]:
        b |= B[y]
    B[x] = b
seedlo,seedhi = fib[(0,0,0,0,0,2,-3,0)]
w,W = fib[s(tuple(-v for v in om7),6)]
assert (rank[w]+36,rank[W]+36)==(118,119)
for z in [w,W,seedlo,seedhi,*range(0,N,599)]:
    sub = np.zeros(N,dtype=bool)
    sub[0] = True
    for i in reversed(aword(z)):
        sub |= sub[S[i]]
    bit = 1<<bid[z]
    assert np.array_equal(sub,[bool(b&bit) for b in B])

def degree(x,z):
    bit = 1<<bid[z]
    if not B[x]&bit:
        return None
    return sum(bool(B[y]&bit) for y in T[x])
def neighbors(x,z,old=False):
    bit = 1<<bid[z]
    ans = []
    for t in np.flatnonzero(up[x]):
        y = int(T[x,t])
        if B[y]&bit and (not old or bid[y]%2):
            ans.append((tuple(map(int,R[t])),rank[y]+36,degree(y,z)))
    return ans
print("seed old top: x length, degree; all upward old-maximal (left root,length,degree)",
      rank[seedhi]+36,degree(seedhi,W),neighbors(seedhi,W,True),flush=True)
for x in (seedlo,seedhi):
    print("seed shortened: x length, degree; all upward J-maximal (left root,length,degree)",
          rank[x]+36,degree(x,w),neighbors(x,w),flush=True)

# Bit-sliced exact addition: one summand B[t x] for each of the 120 left reflections.
topbits = [0]*7
for z in range(N):
    for j in range(7):
        if (rank[z]+36)>>j&1:
            topbits[j] |= 1<<bid[z]
pos, zero = [0]*N,[0]*N
for x,row in enumerate(T.tolist()):
    col = [B[y] for y in row]
    planes = []
    while col:
        carry = []
        while len(col)>1:
            a,b = col.pop(),col.pop()
            c = col.pop() if col else 0
            ab = a^b
            carry.append((a&b)|(ab&c))
            col.append(ab^c)
        planes.append(col[0])
        col = carry
    assert len(planes)==7
    eq = B[x]
    for j in reversed(range(7)):
        assert not (eq & topbits[j] & ~planes[j])
        eq &= ~(topbits[j]^planes[j])
    zero[x],pos[x] = eq,B[x]^eq

# A nonmaximal witness projects up to a maximal witness of the same degree (Lemma 6.1).
above = pos.copy()
for x in reversed(range(N)):
    for y in H[x]:
        above[x] |= above[y]
def witness(x,z):
    bit = 1<<bid[z]
    if not above[x]&bit:
        return None
    while not pos[x]&bit:
        x = next(y for y in H[x] if above[y]&bit)
    return x
for x in (seedlo,seedhi):
    y = witness(x,w)
    print("seed shortened witness (x length,witness length,degree):",
          (rank[x]+36,rank[y]+36,degree(y,w)) if y is not None else (rank[x]+36,None))

def hits(ys):
    anyhit = multiple = 0
    for y in ys:
        multiple |= anyhit & pos[y]
        anyhit |= pos[y]
    return anyhit,multiple
def count(stats,**kw):
    for k,v in kw.items():
        stats[k] += v.bit_count()

oldstats,newstats,transitions,classes = Counter(),Counter(),Counter(),Counter()
eligible_tops = 0
first = []
for xl,xh in pairs:
    oldeligible = odd & zero[xh] & above[xh]
    oldup = [y for y in U[xh] if bid[y]%2]
    oh,om = hits(oldup)
    single = oldeligible & oh & ~om
    count(oldstats,comparable=B[xh]&odd,zero=zero[xh]&odd,eligible=oldeligible,
          single=single,multiple=oldeligible&om,undetected=oldeligible&~oh)
    for x in (xl,xh):
        eligible = even & zero[x] & above[x]
        eligible_tops |= eligible
        allhit,multi = hits(U[x])
        covhit,_ = hits(H[x])
        simplehit = 0
        for t in es:
            if up[x,t]:
                simplehit |= pos[int(T[x,t])]
        failure = eligible & ~allhit
        count(newstats,comparable=B[x]&even,zero=zero[x]&even,eligible=eligible,
              single=eligible&allhit&~multi,multiple=eligible&multi,
              without_simple=eligible&~simplehit,without_cover=eligible&~covhit,
              undetected=failure)
        for label,mask in (("old_single",single>>1),("old_other_eligible",(oldeligible^single)>>1),
                           ("old_ineligible",even^(oldeligible>>1))):
            classes[label] += (eligible&mask).bit_count()
        if single:
            for yh in oldup:
                m = (single & pos[yh])>>1
                if not m:
                    continue
                y = yh if x==xh else mate[yh]
                assert y in U[x]
                for label,b in (("positive",pos[y]),("erased_to_zero",zero[y]),("outside",~B[y])):
                    k = m & b
                    transitions[("all_comparable_lifts",label)] += (k&B[x]).bit_count()
                    transitions[("eligible_lifts",label)] += (k&eligible).bit_count()
        while failure and len(first)<3:
            bit = failure & -failure
            z = inv[bit.bit_length()-1]
            first.append((x,z,witness(x,z)))
            failure ^= bit
print("old control",dict(oldstats))
print("all shortened tops",len(pairs),"tops with eligible starts",eligible_tops.bit_count(),
      "pair counts",dict(newstats))
print("new eligible by original pair class",dict(classes))
print("fate of corresponding lift of old sole detector",dict(transitions))
for x,z,y in first:
    print("FAILURE: product-order reduced words and (length,degree) for x,w,witness")
    for a in (x,z,y):
        print(word(a),(rank[a]+36,degree(a,z)))
    print("complete upward maximal list (left root,length,degree)",neighbors(x,z))
```
