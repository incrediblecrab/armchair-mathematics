```python
from itertools import combinations
from collections import Counter
from functools import lru_cache

S = ((0,1,-1,1), (0,1,1,0), (1,2,1,0), (2,3,1,0), (2,3,-1,0))
IJ = tuple(combinations(range(4), 2))
C, P, JLONG = (3,2,1,0), (1,1,0,0), '0134'

def ref(v,t,D):
    i,j,s,k = t
    b = list(v)
    b[i],b[j] = s*v[j]+D*k, s*v[i]-s*D*k
    return tuple(b)

def act(word,v,D):
    for a in reversed(word):
        v = ref(v,S[int(a)],D)
    return v

def length(c):
    return sum(abs((c[i]+s*c[j])//6) for i,j in IJ for s in (-1,1))

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a ^= b

def mirror(p,b):
    i,j = (h for h in range(4) if p[h]!=b[h])
    s = -(b[j]-p[j])//(b[i]-p[i])
    t = i,j,s,(b[i]-s*p[j])//2
    assert s in (-1,1) and ref(p,t,2)==b
    return t

@lru_cache(None)
def support(t):
    c = ref(C,t,6)
    L = set()
    while c!=C:
        n = length(c)
        i,c = next((i,u) for i,a in enumerate(S)
                   if length(u:=ref(c,a,6))==n-1)
        L.add(i)
    return tuple(sorted(L))

@lru_cache(None)
def saturate(p,c,L):
    n = length(c)
    while True:
        for i in L:
            u = ref(c,S[i],6)
            if length(u)>n:
                p,c,n = ref(p,S[i],2),u,n+1
                break
        else:
            return p,n-4

class Ball:
    def __init__(self,R):
        self.p = p = [P]
        self.c = c = [act(JLONG,C,6)]
        self.index = idx = {P:0}
        self.word = word = ['']
        self.rank = rank = [0]
        parent = [None]
        for v,a in enumerate(p):
            if rank[v]==R:
                break
            for i,t in enumerate(S):
                b = ref(a,t,2)
                if b not in idx:
                    idx[b] = len(p)
                    p.append(b)
                    c.append(ref(c[v],t,6))
                    word.append(str(i)+word[v])
                    rank.append(rank[v]+1)
                    parent.append((i,v))
        assert all(length(b)==r+4 for b,r in zip(c,rank))
        self.I = I = [1]
        covers = [()]
        for v,(i,u) in enumerate(parent[1:],1):
            # Delete the first letter, or delete a letter from its minimal suffix.
            cv = {u}
            for h in covers[u]:
                j = idx[ref(p[h],S[i],2)]
                if rank[j]==rank[v]-1:
                    cv.add(j)
            covers.append(tuple(cv))
            a = 1<<v
            for j in cv:
                a |= I[j]
            I.append(a)
        bound = max(abs(h) for a in p for h in a)
        T = [(i,j,s,k) for i,j in IJ for s in (-1,1)
             for k in range(-bound,bound+1)]
        self.adj,self.up = [],[]
        for v,a in enumerate(p):
            adj = up = fixed = 0
            for t in T:
                b = ref(a,t,2)
                if b==a:
                    fixed += 1
                    continue
                j = idx.get(b)
                if j is None:
                    continue
                bit = 1<<j
                assert not (adj & bit)
                adj |= bit
                if rank[j]>rank[v] and ref(c[v],t,6)==c[j]:
                    up |= bit
            assert fixed==4
            self.adj.append(adj)
            self.up.append(up)
        self.poscache = {}
        print('ball radius, labeled cosets:',R,len(p),flush=True)

    def degree(self,x,v):
        return 4+(self.I[v]&self.adj[x]).bit_count()

    def pos(self,v):
        if v not in self.poscache:
            n = self.rank[v]
            a = self.I[v]
            b = 0
            for x in bits(a):
                q = (a & self.adj[x]).bit_count()-n
                assert q>=0
                if q:
                    b |= 1<<x
            self.poscache[v] = b
        return self.poscache[v]

    def wordmax(self,v):
        return self.word[v]+JLONG

A = Ball(22)
X,Z,W = '4231020134','402321020134','21024321024321020134'
xx,zz,vv = [A.index[act(a,P,2)] for a in (X,Z,W)]
assert all(A.c[v]==act(a,C,6) for v,a in zip((xx,zz,vv),(X,Z,W)))
assert A.degree(xx,vv)==20 and A.degree(zz,vv)==21
assert A.I[vv].bit_count()==342 and A.I[zz]>>xx&1

seeds = []
lengths, shapes, nonsph = Counter(), Counter(), Counter()
R = 22
for v in range(len(A.p)):
    positive = A.pos(v)
    if not positive:
        continue
    for x in bits(A.I[v]^positive):
        d = A.up[x]&positive
        if not d or d&(d-1):
            continue
        y = d.bit_length()-1
        t = mirror(A.p[x],A.p[y])
        L = support(t)
        lengths[A.rank[v]] += 1
        shapes[len(L)] += 1
        if len(L)==5:
            nonsph[A.rank[v]] += 1
            continue
        target,r = saturate(A.p[v],A.c[v],L)
        assert r>A.rank[v]
        R = max(R,r)
        seeds.append((v,x,y,t,target,r))
assert sum(k for n,k in lengths.items() if n<=16)==148
print('sole-detector pairs by original minimal top length:',sorted(lengths.items()))
print('by detector support size:',sorted(shapes.items()),'nonspherical:',sorted(nonsph.items()))
print('finite saturations:',len(seeds),'largest resulting minimal top length:',R,flush=True)

B = A if R==22 else Ball(R)
assert B.p[:len(A.p)]==A.p
gain, fate, retained, detector_counts, distinct = Counter(), Counter(), Counter(), Counter(), set()
examples, candidate = {}, None
for v,x,y,t,target,r in seeds:
    u = B.index[target]
    assert B.rank[u]==r and B.I[v]&~B.I[u]==0
    m = r-B.rank[v]
    q = B.degree(x,u)-(r+4)
    assert B.degree(y,u)==B.degree(x,u) and q>=0
    gain[len(support(t)),m,q] += 1
    if q:
        fate['start becomes positive'] += 1
        continue
    # Maximal lifts suffice for witnesses, not for individual reflection edges.
    pos = B.pos(u)
    oldpos = A.pos(v)
    oldz = next((z for z in bits(oldpos&pos) if B.I[z]>>x&1),None)
    z = oldz if oldz is not None else next(
        (z for z in bits(pos) if B.I[z]>>x&1),None)
    if z is None:
        fate['zero start, no positive witness'] += 1
        continue
    fate['zero start, positive witness'] += 1
    retained['old positive witness survives' if oldz is not None else 'new positive witness only'] += 1
    distinct.add((u,x))
    rows = []
    for h in bits(B.up[x]&B.I[u]):
        rows.append((mirror(B.p[x],B.p[h]),B.rank[h]+4,B.degree(h,u),
                     not bool(B.I[v]>>h&1)))
    positives = [a for a in rows if a[2]>r+4]
    nc = sum(a[1]==B.rank[x]+5 for a in positives)
    detector_counts[nc,len(positives)-nc] += 1
    record = (B.wordmax(x),B.wordmax(v),t,B.wordmax(u),B.wordmax(z),
              B.degree(x,u),B.degree(z,u),sorted(rows,key=lambda a:(a[1],a[0])))
    if not positives and candidate is None:
        candidate = record
    examples.setdefault('retained' if oldz is not None else 'new-only',record)

print('(support size, top gain, resulting start defect) -> pairs:',sorted(gain.items()))
print('outcomes:',dict(fate))
print('witness retention at eligible zero starts:',dict(retained),'distinct enlarged eligible pairs:',len(distinct))
print('(positive maximal covers, positive maximal noncovers) -> surviving seeds:',sorted(detector_counts.items()))
for k,a in examples.items():
    print('example',k,'(x,old w,t,new w,z,dx,dz,all upward maximal neighbors [mirror,length,degree,new]):',a)
print('counterexample:',candidate)
```
