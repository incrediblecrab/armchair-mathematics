```python
from pathlib import Path
src = r'''
from itertools import product, combinations
from functools import lru_cache
from collections import Counter

# Local vertices: 0=hub, 1,2=left seam, 3,4=right seam, >=5 private.
H,A,B,C,D,X,Y = range(7)
def edge(a,b):
    return tuple(sorted((a,b)))
def cycle(p):
    return {edge(p[i-1],p[i]) for i in range(len(p))}
def triang(p):
    if len(p)<=3:
        return [frozenset()]
    ans=set()
    for i in range(1,len(p)-1):
        for u in triang(p[:i+1]):
            for v in triang(p[i:]):
                ans.add(frozenset((u|v|{edge(p[0],p[i]),edge(p[i],p[-1])})-cycle(p)))
    return sorted(ans,key=lambda s:sorted(s))

class Tile:
    def __init__(self,name,edges,sub=None):
        self.name,self.e,self.sub=name,set(edges),sub
        vs=sorted(set().union(*map(set,self.e)))
        N=self.N={i:{b if a==i else a for a,b in self.e if i in (a,b)} for i in vs}
        self.side=[]
        for a,b in ((A,B),(C,D)):
            # Local degree and bitset of neighbors possibly counted on both sides.
            self.side.append(tuple((len(N.get(i,())),int(H in N.get(i,()))+2*int(j in N.get(i,())))
                                   for i,j in ((a,b),(b,a))))
        self.rows=[]
        self.left={}
        seen=set()
        c=[-1]*(max(vs+[4])+1)
        c[H]=0
        for vals in product(range(4),repeat=len(vs)-1):
            for i,t in zip(vs[1:],vals):
                c[i]=t
            masks={i:sum({1<<c[j] for j in N[i]}) for i in vs}
            if any(masks[i].bit_count()<min(3,len(N[i])) for i in vs if i>=5):
                continue
            def sig(a,b):
                return (c[a],c[b],masks.get(a,0),masks.get(b,0))
            l,r=sig(A,B),sig(C,D)
            key=l,r,masks[H]
            if key not in seen:
                seen.add(key)
                self.rows.append((*key,tuple(c)))
        self.rows.sort(key=lambda t:-(sum(x.bit_count() for x in t[0][2:]+t[1][2:])+t[2].bit_count()))
        self.right=Counter()
        for i,(l,r,h,c) in enumerate(self.rows):
            self.left.setdefault(l,[]).append(i)
            self.right[r]+=1

T={}
def put(name,e,sub=None):
    T[name]=Tile(name,e,sub)
    return name

core=cycle((H,A,C))
gap=put('G',core)
halves=[put('TL',core|cycle((A,C,B))),put('TR',core|cycle((A,C,D)))]
tooth=put('E',core|cycle((A,C,X)))
qpoly=(A,C,D,B)
Q=[]
for j,extra in enumerate(triang(qpoly)+[frozenset(edge(X,i) for i in qpoly)]):
    for ear in (0,1):
        Q.append(put('Q'+str(j)+str(ear),core|cycle(qpoly)|extra|
                     (cycle((B,D,Y)) if ear else set())))
ppoly=(A,C,D,X,B)
P=[put('P'+str(i),core|cycle(ppoly)|e) for i,e in enumerate(triang(ppoly))]
S=[]
for l,r in product(range(2),repeat=2):
    poly=(H,)+( (B,) if l else () )+(A,C)+( (D,) if r else () )
    for i,e in enumerate(triang(poly)):
        S.append(put('S%d%d%d'%(l,r,i),cycle(poly)|e,(l,r)))

def legal(u,v):
    a,b=T[u],T[v]
    if a.sub is None or b.sub is None:
        return a.sub==b.sub
    if a.sub[1]!=b.sub[0]:
        return False
    return not (a.sub[1] and edge(H,C) in a.e and edge(H,A) in b.e)

@lru_cache(None)
def degreq(u,v):
    return tuple(min(3,d+f-(a&b).bit_count()) for (d,a),(f,b) in zip(T[u].side[1],T[v].side[0]))

def matches(r,l,k):
    return ((r[0]==l[0] or min(r[0],l[0])<0) and
            (r[1]==l[1] or min(r[1],l[1])<0) and
            (r[2]|l[2]).bit_count()>=k[0] and (r[3]|l[3]).bit_count()>=k[1])

@lru_cache(None)
def options(u,r,v):
    k=degreq(u,v)
    ids=[i for l,ii in T[v].left.items() if matches(r,l,k) for i in ii]
    # The first enabling row for a given outgoing state and hub mask suffices.
    ids.sort()
    out={}
    for i in ids:
        l,s,h,c=T[v].rows[i]
        out.setdefault((s,h),i)
    return tuple(out.values())

@lru_cache(None)
def pressure(u,v):
    k=degreq(u,v)
    R,L=T[u].right,T[v].left
    goodr,goodl=set(),set()
    pairs=eqpairs=0
    for r,n in R.items():
        for l,ii in L.items():
            if matches(r,l,(0,0)):
                eqpairs+=n*len(ii)
                if matches(r,l,k):
                    pairs+=n*len(ii)
                    goodr.add(r); goodl.add(l)
    # Counts of distinct half-seam signatures with no mate and joined row counts.
    return (len(R)-len(goodr),len(R),len(L)-len(goodl),len(L),pairs,eqpairs)

def priority(p):
    a,b,c,d,e,f=p
    return min(a/b,c/d),max(a/b,c/d),1-e/f

def buildcheck(w,ids):
    n=len(w)
    edges=set()
    colors={}
    def vid(i,v):
        if v==0: return ('h',)
        if v<=4: return ((i+(v>=3))%n,1+(v%2==0))
        return ('p',i,v)
    for i,(s,j) in enumerate(zip(w,ids)):
        t=T[s]; c=t.rows[j][3]
        for a,b in t.e:
            va,vb=vid(i,a),vid(i,b)
            edges.add(frozenset((va,vb)))
            for x,k in ((va,c[a]),(vb,c[b])):
                assert colors.setdefault(x,k)==k
    N={x:set() for x in colors}
    for e in edges:
        a,b=e; N[a].add(b); N[b].add(a)
    for x,nb in N.items():
        assert len({colors[y] for y in nb})>=min(3,len(nb)),(w,x,nb,colors)
    return len(N),len(edges),len({colors[y] for y in N[('h',)]})

def canonical(s):
    t=[]
    for c in s[:2]:
        if c>0 and c not in t: t.append(c)
    return t==list(range(1,1+len(t)))

def solve(base,power):
    w=tuple(base)*power
    n=len(w)
    assert n>=3 and all(legal(w[i-1],w[i]) for i in range(n))
    # Start just after the most restrictive junction's incoming tile.
    j=max(range(n),key=lambda i:priority(pressure(w[i-1],w[i])))
    w=w[j:]+w[:j]
    for start in T[w[-1]].right:
        if not canonical(start): continue
        dead=set()
        def visit(i,r,h):
            if i==n:
                return () if r==start and h.bit_count()>=3 else None
            key=i,r,h
            if key in dead: return None
            for z in options(w[i-1],r,w[i]):
                _,rr,hh,_=T[w[i]].rows[z]
                if i==n-1 and rr!=start: continue
                path=visit(i+1,rr,h|hh)
                if path is not None: return (z,)+path
            dead.add(key)
            return None
        ids=visit(0,start,0)
        if ids is not None:
            return buildcheck(w,ids)
    return None

families={'interrupted':(gap,*halves,tooth,*Q[::2]),'quad':tuple(Q),
          'pent':tuple(P),'spoke':tuple(S)}
def skip(f,w,n):
    if f=='quad' and n%4==0: return True
    if f=='interrupted' and (gap not in w or all(x==gap for x in w)): return True
    return f=='spoke' and all(T[x].sub==(0,0) for x in w)
'''
path=Path('sector_sweep_14.py')
path.write_text(src)
exec(compile(src,str(path),'exec'))
print('Pentagon diagonals:',[sorted(e) for e in triang(ppoly)])
print('Tile row counts:',{k:len(t.rows) for k,t in T.items()},flush=True)

# First pass: rank every legal ordered junction. Test all one- and two-letter
# cyclic periods at every listed admissible exponent, including reversed joins.
for f,alphabet in families.items():
    pairs=[(u,v) for u in alphabet for v in alphabet if legal(u,v)]
    best=max(pairs,key=lambda p:priority(pressure(*p)))
    print(f,'legal junctions',len(pairs),'most restrictive',best,pressure(*best),flush=True)
    stats=Counter()
    for length in (1,2):
        for w in product(alphabet,repeat=length):
            if w!=min(w[i:]+w[:i] for i in range(length)): continue
            if not all(legal(w[i-1],w[i]) for i in range(length)): continue
            for k in (2,3,4,5,7):
                n=k*length
                if n<3 or skip(f,w,n): continue
                ans=solve(w,k)
                if ans is None:
                    print('NO CLOSED STATE',f,w,k,flush=True)
                    raise SystemExit
                stats[n]+=1
    print(f,'verified colorings by circumference',sorted(stats.items()),flush=True)
```
