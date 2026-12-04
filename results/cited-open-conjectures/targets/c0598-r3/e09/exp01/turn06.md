```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from hashlib import sha256

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def add(H,m):
    return tuple(x|(((m>>i)&1)<<len(H)) for i,x in enumerate(H))+(m,)

# Generate forbidden local configurations directly from the 360 labeled
# six-vertex paths. No graph library or path-recognition heuristic is used.
pairs=lambda n: tuple(combinations(range(n),2))
P6={frozenset(tuple(sorted(e)) for e in zip(p,p[1:])) for p in permutations(range(6))}
assert len(P6)==360
bad5={}; bad4={}
for edges in P6:
    for k in (4,5):
        f=sum(1<<j for j,e in enumerate(pairs(k)) if e in edges)
        x=sum(1<<i for i in range(k) if (i,k) in edges)
        if k==5:
            bad5[f]=bad5.get(f,0)|(1<<x)
        elif (4,5) in edges:
            y=sum(1<<i for i in range(4) if (i,5) in edges)
            bad4.setdefault(f,[0]*16)[x]|=1<<y

@lru_cache(None)
def projections(h,I):
    return tuple(sum(((x>>i)&1)<<a for a,i in enumerate(I)) for x in range(1<<h))

def subcode(H,I):
    return sum(1<<z for z,(a,b) in enumerate(pairs(len(I))) if H[I[a]]>>I[b]&1)

@lru_cache(None)
def moves(H):
    T=tuple(combinations_with_replacement(range(len(H)),3))
    ix={c:i for i,c in enumerate(T)}
    near=[tuple(bits(m|1<<i)) for i,m in enumerate(H)]
    M=[tuple(sorted({ix[tuple(sorted(d))] for d in product(*(near[v] for v in c))})) for c in T]
    return T,ix,M

class Arena:
    def __init__(self,H,base,n,d,mincost):
        self.H=H; self.base=base; self.n=n; self.d=d; self.mincost=mincost
        h=len(H); self.h=h
        mask=(1<<base)-1
        left=n-h if n is not None else 10**6
        cap=[d-m.bit_count() for m in H]
        tight=sum(1<<i for i,c in enumerate(cap) if c<=0)
        nearly=sum(1<<i for i,c in enumerate(cap) if c==1)
        slack=sum(cap[:base])-mincost*left if n is not None else 10**6
        forbidden=0
        for I in combinations(range(h),5):
            f=bad5.get(subcode(H,I),0)
            if f:
                proj=projections(h,I)
                forbidden|=sum(1<<x for x,v in enumerate(proj) if f>>v&1)
        rows=[x for x in range(1,1<<h) if left>0 and x&mask and not x&tight and
              x.bit_count()<=d and (x&mask).bit_count()-mincost<=slack and not forbidden>>x&1]
        self.rows=rows
        self.ixrow={m:i+h for i,m in enumerate(rows)}
        r=h+len(rows); self.full=(1<<r)-1
        F=list(H)+rows[:]
        for j,x in enumerate(rows,h):
            for i in bits(x): F[i]|=1<<j
        nb=[z|1<<i for i,z in enumerate(F)]
        allrows=(1<<len(rows))-1
        dis=[0]*len(rows)
        if left>=2:
            for I in combinations(range(h),4):
                bad=bad4.get(subcode(H,I))
                if bad is None: continue
                pr=projections(h,I); lab=[pr[x] for x in rows]
                groups=[0]*16
                for j,q in enumerate(lab): groups[q]|=1<<j
                invalid=[sum(groups[y] for y in bits(z)) for z in bad]
                for j,q in enumerate(lab): dis[j]|=invalid[q]
            extra=[(x&mask).bit_count()-mincost for x in rows]
            exsets={q:sum(1<<j for j,e in enumerate(extra) if q+e>slack) for q in set(extra)}
            saturated=sum(1<<j for j,x in enumerate(rows) if x.bit_count()>=d)
            for j,x in enumerate(rows):
                if x.bit_count()>=d: continue
                block=dis[j]|saturated|exsets[extra[j]]
                for i in bits(x&nearly): block|=F[i]>>h
                nb[h+j]|=(allrows&~block)<<h
        self.N=nb
        self.T,self.ix,self.M=moves(H)
        self.S=[self.full&~(nb[a]|nb[b]|nb[c]) for a,b,c in self.T]
        if min(cap)<0 or slack<0 or (n is not None and left and not rows):
            self.S=[0]*len(self.T)

    def close(self):
        old=self.S
        steps=0
        while all(old):
            image={}
            for s in set(old):
                u=0
                for j in bits(s): u|=self.N[j]
                image[s]=u
            pred=[image[s] for s in old]
            new=[]
            for s,ds in zip(old,self.M):
                for i in ds:
                    s&=pred[i]
                    if not s: break
                new.append(s)
            if new==old: break
            old=new; steps+=1
        # A winning initial triple rules out this entire marked branch,
        # not just the particular robber position being tested.
        if not all(old): old=[0]*len(old)
        self.S=old
        return steps

def attach(a,x):
    child=Arena(add(a.H,x),a.base,a.n,a.d,a.mincost)
    h=a.h
    labels=list(range(h))+[a.ixrow[x]]+[a.ixrow[y&((1<<h)-1)] for y in child.rows]
    groups=[0]*len(a.N)
    for i,j in enumerate(labels): groups[j]|=1<<i
    return child,groups,tuple(child.ix[c] for c in a.T)

def exchange(a,children):
    # A robber at a genuinely new vertex can be marked: after this, cops
    # may use that specific vertex and its exact incident edges to H.
    # Conversely a child state with all cops on H projects to the parent.
    rounds=0
    while all(a.S):
        old=a.S[:]
        for x,(b,groups,ix) in children.items():
            cache={}
            for i,s in enumerate(old):
                if s not in cache:
                    z=0
                    for j in bits(s): z|=groups[j]
                    cache[s]=z
                b.S[ix[i]]&=cache[s]
            b.close()
            bit=1<<a.ixrow[x]
            for i,j in enumerate(ix):
                if not b.S[j]>>a.h&1: a.S[i]&=~bit
        a.close()
        if a.S==old: break
        rounds+=1
    return rounds

def best(a):
    mask=(1<<a.h)-1
    return min((s.bit_count(),c,tuple(a.rows[j-a.h] for j in bits(s)))
               for c,s in zip(a.T,a.S) if not s&mask)

def test(H,n,d,mincost,budget,deep,label):
    t0=monotonic(); deadline=t0+budget
    a=Arena(H,len(H),n,d,mincost)
    a.close()
    dig=sha256()
    def summary(stage):
        z=sum(s.bit_count() for s in a.S)
        sel=best(a)
        dig.update(repr((stage,a.S)).encode())
        print(label,stage,"states",z,"best (count,placement,traces)",sel,
              "time",round(monotonic()-t0,2),flush=True)
        return sel
    summary("unmarked")
    kids={}
    for x in a.rows:
        if monotonic()>deadline: break
        kids[x]=attach(a,x)
    q=exchange(a,kids); sel=summary(("one marked",len(kids),len(a.rows),q))
    seen=set()
    while deep and all(a.S) and monotonic()<deadline:
        todo=[x for x in sel[2] if x in kids and x not in seen]
        if not todo: break
        x=todo[0]; seen.add(x)
        b=kids[x][0]; sub={}
        # Prioritize rows in the smallest disjunctions of the already
        # refined intermediate kernel. Partial child coverage is sound.
        order=Counter()
        for s in b.S:
            if not s&((1<<b.h)-1):
                for j in bits(s): order[b.rows[j-b.h]]+=1000//s.bit_count()
        for y in sorted(b.rows,key=lambda y:(-order[y],y)):
            if monotonic()>=deadline: break
            sub[y]=attach(b,y)
        q2=exchange(b,sub)
        q=exchange(a,kids)
        sel=summary(("two marked",x,len(sub),len(b.rows),q2,q))
        del sub
    print(label,"excluded",not all(a.S),"digest",dig.hexdigest(),flush=True)
    moves.cache_clear()
    return not all(a.S)

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
test(C,None,999,2,65,True,"C6 arbitrary order/degree")
test(C,24,9,2,55,True,"C6 exact n=24 cap=9")
test(C,23,8,2,30,True,"C6 replay n=23 cap=8")

# These independent biclique tests enumerate every within-side pattern
# allowed by the stated order and degree, rather than assuming a biclique
# is induced. An internal edge costs two units of incidence slack.
def join(a,b,internal):
    H=[((1<<b)-1)<<a]*a+[(1<<a)-1]*b
    for i,j in internal:
        H[i]|=1<<j; H[j]|=1<<i
    return tuple(H)
for n,d,a,b in ((24,6,3,3),(24,6,4,4),(24,6,3,4),(23,5,1,5),(24,5,1,5)):
    slack=(d+1)*(a+b)-2*a*b-n
    assert 0<=slack<=3
    patterns=[()]
    if slack>=2:
        if a>=2 and b<d: patterns.append(((0,1),))
        if b>=2 and a<d and not a==b: patterns.append(((a,a+1),))
    for pat in patterns:
        test(join(a,b,pat),n,d,1,8,True,("biclique",n,d,a,b,pat))
```
